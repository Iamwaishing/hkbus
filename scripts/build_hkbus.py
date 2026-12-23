import concurrent.futures
import csv
import datetime
import io
import json
import math
import re
import time
import urllib.parse
import xml.etree.ElementTree as ET
import zipfile
from collections import defaultdict
from pathlib import Path

import requests

KMB_API_BASE = "https://data.etabus.gov.hk/v1/transport/kmb"
CTB_API_BASE = "https://rt.data.gov.hk/v2/transport/citybus"
TD_ROUTE_BUS_XML_URL = "https://static.data.gov.hk/td/routes-fares-xml/ROUTE_BUS.xml"
TD_GTFS_ZIP_URL = "https://static.data.gov.hk/td/pt-headway-en/gtfs.zip"
HOLIDAY_1823_TC_JSON_URL = "https://www.1823.gov.hk/common/ical/tc.json"
HOLIDAY_1823_TC_ICS_URL = "https://www.1823.gov.hk/common/ical/tc.ics"

CSDI_BUS_DATASET_ID = "td_rcd_1638844988873_41214"
CSDI_METADATA_XML_URL = f"https://portal.csdi.gov.hk/csdi-webpage/metadata/{CSDI_BUS_DATASET_ID}"
CSDI_WFS_BASE_URL = f"https://portal.csdi.gov.hk/server/services/common/{CSDI_BUS_DATASET_ID}/MapServer/WFSServer"

OUTPUT_DATA_DIR = Path("_site/data")
OUTPUT_ROUTES_DIR = OUTPUT_DATA_DIR / "routes"

HTTP_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "zh-HK,zh;q=0.9,en;q=0.8",
}

POLE_CODE_PATTERN = re.compile(r"\s*\(([A-Z]{2}\d{2,4}(?:-[A-Z0-9-]+)?)\)\s*$")
ROUTE_SORT_PATTERN = re.compile(r"^([A-Z]*)(\d+)([A-Z]*)$")
EARTH_RADIUS_METERS = 6371000.0
JOINT_STOP_MAX_DISTANCE_METERS = 120.0
GTFS_STOP_MAX_DISTANCE_METERS = 180.0
WAYPOINT_STITCH_MAX_METERS = 25.0
WAYPOINT_SIMPLIFY_TOLERANCE_DEG = 0.00004
CTB_FETCH_WORKERS = 12


def create_http_session() -> requests.Session:
    session = requests.Session()
    adapter = requests.adapters.HTTPAdapter(
        pool_connections=CTB_FETCH_WORKERS * 2,
        pool_maxsize=CTB_FETCH_WORKERS * 2,
    )
    session.mount("https://", adapter)
    session.mount("http://", adapter)
    session.headers.update(HTTP_HEADERS)
    return session


def fetch_bytes_with_retry(
    session: requests.Session,
    url: str,
    timeout: int = 30,
    max_attempts: int = 5,
) -> bytes:
    last_error = None
    for attempt in range(1, max_attempts + 1):
        try:
            response = session.get(url, timeout=timeout)
            if response.status_code == 200:
                return response.content
            if response.status_code in (403, 429, 500, 502, 503, 504):
                last_error = RuntimeError(f"HTTP {response.status_code} for {url}")
            else:
                response.raise_for_status()
        except requests.RequestException as exc:
            last_error = exc
        backoff_seconds = min(2.0 ** (attempt - 1), 16.0)
        time.sleep(backoff_seconds)
    raise RuntimeError(f"Failed to fetch {url} after {max_attempts} attempts: {last_error}")


def fetch_json_with_retry(
    session: requests.Session,
    url: str,
    timeout: int = 30,
    max_attempts: int = 5,
) -> dict:
    raw_bytes = fetch_bytes_with_retry(session, url, timeout=timeout, max_attempts=max_attempts)
    return json.loads(raw_bytes.decode("utf-8-sig"))


def parse_float(value) -> float | None:
    if value is None or value == "":
        return None
    try:
        parsed = float(value)
        if math.isnan(parsed) or math.isinf(parsed):
            return None
        return parsed
    except (TypeError, ValueError):
        return None


def round_coord(value: float | None) -> float | None:
    if value is None:
        return None
    return round(value, 5)


def haversine_meters(lat1: float | None, lng1: float | None, lat2: float | None, lng2: float | None) -> float:
    if None in (lat1, lng1, lat2, lng2):
        return float("inf")
    phi1 = math.radians(lat1)
    phi2 = math.radians(lat2)
    delta_phi = math.radians(lat2 - lat1)
    delta_lambda = math.radians(lng2 - lng1)
    sin_half_phi = math.sin(delta_phi / 2.0)
    sin_half_lambda = math.sin(delta_lambda / 2.0)
    arc = sin_half_phi * sin_half_phi + math.cos(phi1) * math.cos(phi2) * sin_half_lambda * sin_half_lambda
    return 2.0 * EARTH_RADIUS_METERS * math.atan2(math.sqrt(arc), math.sqrt(max(0.0, 1.0 - arc)))


def clean_stop_name_and_pole(raw_name: str) -> tuple[str, str]:
    cleaned = (raw_name or "").strip()
    match = POLE_CODE_PATTERN.search(cleaned)
    if not match:
        return cleaned, ""
    full_code = match.group(1)
    short_pole = full_code.split("-")[0]
    stripped_name = cleaned[: match.start()].strip()
    return stripped_name or cleaned, short_pole


def is_circular_destination(dest_tc: str, dest_en: str) -> bool:
    return ("循環線" in (dest_tc or "")) or ("CIRCULAR" in (dest_en or "").upper())


def route_sort_key(route_code: str) -> tuple:
    upper = (route_code or "").upper().strip()
    match = ROUTE_SORT_PATTERN.match(upper)
    if match:
        prefix, digits, suffix = match.groups()
        return (0 if not prefix else 1, prefix, int(digits), suffix, upper)
    return (2, upper, 0, "", upper)


def safe_route_filename(operator_key: str, route_code: str) -> str:
    sanitized = re.sub(r"[^A-Za-z0-9_-]", "_", route_code.strip().upper())
    return f"{operator_key}-{sanitized}.json"


def format_price(value: float | None) -> str:
    if value is None:
        return ""
    return f"{value:.1f}"


def perpendicular_distance_deg(point: list[float], start: list[float], end: list[float]) -> float:
    dx = end[1] - start[1]
    dy = end[0] - start[0]
    if dx == 0.0 and dy == 0.0:
        return math.hypot(point[0] - start[0], point[1] - start[1])
    numerator = abs(dx * (start[0] - point[0]) - (start[1] - point[1]) * dy)
    return numerator / math.hypot(dx, dy)


def simplify_polyline_douglas_peucker(points: list[list[float]], tolerance_deg: float) -> list[list[float]]:
    if len(points) <= 2:
        return points

    keep = [False] * len(points)
    keep[0] = True
    keep[-1] = True
    stack = [(0, len(points) - 1)]

    while stack:
        start_idx, end_idx = stack.pop()
        max_dist = -1.0
        split_idx = -1
        start_pt = points[start_idx]
        end_pt = points[end_idx]

        for idx in range(start_idx + 1, end_idx):
            dist = perpendicular_distance_deg(points[idx], start_pt, end_pt)
            if dist > max_dist:
                max_dist = dist
                split_idx = idx

        if max_dist > tolerance_deg and split_idx != -1:
            keep[split_idx] = True
            stack.append((start_idx, split_idx))
            stack.append((split_idx, end_idx))

    return [points[i] for i, flag in enumerate(keep) if flag]


def extract_and_simplify_geojson_segments(geometry: dict | None) -> list[list[list[float]]]:
    if not geometry:
        return []
    geom_type = geometry.get("type")
    coords = geometry.get("coordinates")
    if not coords:
        return []

    raw_lines = []
    if geom_type == "LineString":
        raw_lines = [coords]
    elif geom_type == "MultiLineString":
        raw_lines = coords
    else:
        return []

    converted_lines: list[list[list[float]]] = []
    for line in raw_lines:
        segment: list[list[float]] = []
        for coord in line:
            if not isinstance(coord, (list, tuple)) or len(coord) < 2:
                continue
            lng = parse_float(coord[0])
            lat = parse_float(coord[1])
            if lat is None or lng is None:
                continue
            if not (22.0 <= lat <= 22.7 and 113.7 <= lng <= 114.6):
                continue
            pt = [round(lat, 5), round(lng, 5)]
            if not segment or segment[-1] != pt:
                segment.append(pt)
        if len(segment) >= 2:
            converted_lines.append(segment)

    if not converted_lines:
        return []

    stitched: list[list[list[float]]] = [converted_lines[0]]
    for seg in converted_lines[1:]:
        prev_end = stitched[-1][-1]
        next_start = seg[0]
        if haversine_meters(prev_end[0], prev_end[1], next_start[0], next_start[1]) <= WAYPOINT_STITCH_MAX_METERS:
            if stitched[-1][-1] == seg[0]:
                stitched[-1].extend(seg[1:])
            else:
                stitched[-1].extend(seg)
        else:
            stitched.append(seg)

    simplified: list[list[list[float]]] = []
    for seg in stitched:
        reduced = simplify_polyline_douglas_peucker(seg, WAYPOINT_SIMPLIFY_TOLERANCE_DEG)
        if len(reduced) >= 2:
            simplified.append(reduced)

    return simplified


def discover_csdi_geojson_download_url(session: requests.Session) -> str | None:
    xml_bytes = fetch_bytes_with_retry(session, CSDI_METADATA_XML_URL, timeout=30, max_attempts=3)
    root = ET.fromstring(xml_bytes)

    for resource in root.iter():
        if not resource.tag.endswith("CI_OnlineResource"):
            continue
        url_text = ""
        meta_texts = []
        for child in resource.iter():
            tag_name = child.tag.split("}")[-1]
            text_val = (child.text or "").strip()
            if not text_val:
                continue
            if tag_name == "URL":
                url_text = text_val
            elif tag_name in ("CharacterString", "Anchor"):
                meta_texts.append(text_val.upper())

        if not url_text:
            continue
        joined_meta = " ".join(meta_texts)
        if "GEOJSON" in joined_meta or url_text.lower().endswith("/geojson"):
            return url_text

    return None


def parse_geojson_bytes(raw_bytes: bytes) -> list[dict]:
    if raw_bytes[:2] == b"PK":
        with zipfile.ZipFile(io.BytesIO(raw_bytes)) as archive:
            candidates = [
                name
                for name in archive.namelist()
                if name.lower().endswith((".geojson", ".json")) and not name.startswith("__MACOSX")
            ]
            if not candidates:
                return []
            with archive.open(candidates[0]) as fh:
                payload = json.loads(fh.read().decode("utf-8-sig"))
                return payload.get("features", [])
    payload = json.loads(raw_bytes.decode("utf-8-sig"))
    return payload.get("features", [])


def fetch_csdi_features_via_wfs(session: requests.Session) -> list[dict]:
    caps_url = f"{CSDI_WFS_BASE_URL}?service=WFS&version=2.0.0&request=GetCapabilities"
    caps_bytes = fetch_bytes_with_retry(session, caps_url, timeout=30, max_attempts=3)
    caps_root = ET.fromstring(caps_bytes)

    typename = None
    for elem in caps_root.iter():
        if elem.tag.split("}")[-1] == "FeatureType":
            for child in elem:
                if child.tag.split("}")[-1] == "Name" and (child.text or "").strip():
                    typename = child.text.strip()
                    break
        if typename:
            break

    if not typename:
        raise RuntimeError("Could not determine WFS FeatureType Name for CSDI Bus Route")

    features: list[dict] = []
    page_size = 500
    start_index = 0

    while True:
        params = urllib.parse.urlencode(
            {
                "service": "WFS",
                "version": "2.0.0",
                "request": "GetFeature",
                "typeNames": typename,
                "outputFormat": "GEOJSON",
                "srsName": "EPSG:4326",
                "count": page_size,
                "startIndex": start_index,
            }
        )
        page_url = f"{CSDI_WFS_BASE_URL}?{params}"
        payload = fetch_json_with_retry(session, page_url, timeout=60, max_attempts=4)
        batch = payload.get("features", [])
        if not batch:
            break
        features.extend(batch)
        if len(batch) < page_size:
            break
        start_index += page_size

    return features


def get_case_insensitive_prop(props: dict, *keys: str) -> str:
    lower_map = {k.lower(): v for k, v in props.items()}
    for key in keys:
        val = lower_map.get(key.lower())
        if val is not None and str(val).strip() != "":
            return str(val).strip()
    return ""


def fetch_csdi_bus_waypoints(session: requests.Session) -> dict:
    print("[STEP] Fetching Hong Kong Government CSDI bus route road geometry (Waypoints)...")
    features: list[dict] = []

    try:
        download_url = discover_csdi_geojson_download_url(session)
        if download_url:
            print(f"[INFO] Downloading CSDI GeoJSON from {download_url}")
            raw_bytes = fetch_bytes_with_retry(session, download_url, timeout=120, max_attempts=3)
            features = parse_geojson_bytes(raw_bytes)
    except Exception as exc:
        print(f"[WARN] CSDI static GeoJSON download failed ({exc}), trying WFS fallback...")

    if not features:
        try:
            print("[INFO] Fetching CSDI Bus Route GeoJSON via WFS 2.0 API...")
            features = fetch_csdi_features_via_wfs(session)
        except Exception as exc:
            print(f"[WARN] CSDI WFS fallback also failed ({exc}); continuing with stop-to-stop fallback")
            return {"byRouteId": {}, "byRouteName": {}, "featureCount": 0}

    by_route_id: dict[str, list[dict]] = defaultdict(list)
    by_route_name: dict[str, list[dict]] = defaultdict(list)
    valid_count = 0

    for feat in features:
        props = feat.get("properties") or {}
        segments = extract_and_simplify_geojson_segments(feat.get("geometry"))
        if not segments:
            continue

        route_id = get_case_insensitive_prop(props, "ROUTE_ID", "routeId")
        route_seq = get_case_insensitive_prop(props, "ROUTE_SEQ", "routeSeq")
        route_name = get_case_insensitive_prop(props, "ROUTE_NAMEE", "routeNameE", "ROUTE_NAMEC", "routeNameC").upper()
        company_code = get_case_insensitive_prop(props, "COMPANY_CODE", "companyCode").upper()

        flat_points = [pt for seg in segments for pt in seg]
        entry = {
            "routeId": route_id,
            "routeSeq": route_seq,
            "routeName": route_name,
            "companyCode": company_code,
            "segments": segments,
            "startPt": flat_points[0],
            "endPt": flat_points[-1],
            "flatPoints": flat_points,
        }
        if route_id:
            by_route_id[route_id].append(entry)
        if route_name:
            by_route_name[route_name].append(entry)
        valid_count += 1

    print(f"[OK] CSDI waypoints loaded: {valid_count} road geometry features ({len(by_route_id)} unique ROUTE_IDs)")
    return {"byRouteId": by_route_id, "byRouteName": by_route_name, "featureCount": valid_count}


def min_distance_to_points_meters(lat: float, lng: float, points: list[list[float]]) -> float:
    best = float("inf")
    step = max(1, len(points) // 160)
    for idx in range(0, len(points), step):
        pt = points[idx]
        dist = haversine_meters(lat, lng, pt[0], pt[1])
        if dist < best:
            best = dist
    end_pt = points[-1]
    end_dist = haversine_meters(lat, lng, end_pt[0], end_pt[1])
    return min(best, end_dist)


def match_csdi_waypoints_for_variant(
    route_code: str,
    operator_key: str,
    best_td_route_id: str | None,
    stops_list: list[dict],
    csdi_data: dict,
) -> list[list[list[float]]] | None:
    if not stops_list or csdi_data.get("featureCount", 0) == 0:
        return None

    candidates: list[dict] = []
    if best_td_route_id and best_td_route_id in csdi_data["byRouteId"]:
        candidates = csdi_data["byRouteId"][best_td_route_id]
    elif route_code in csdi_data["byRouteName"]:
        all_named = csdi_data["byRouteName"][route_code]
        candidates = [
            item
            for item in all_named
            if not item["companyCode"]
            or (operator_key == "ctb" and "CTB" in item["companyCode"])
            or (operator_key == "lwb" and "LWB" in item["companyCode"])
            or (operator_key == "kmb" and "KMB" in item["companyCode"])
            or (operator_key == "joint")
        ] or all_named

    if not candidates:
        return None

    valid_stops = [s for s in stops_list if s.get("lat") is not None and s.get("lng") is not None]
    if len(valid_stops) < 2:
        return None

    first_stop = valid_stops[0]
    last_stop = valid_stops[-1]
    sample_indices = sorted(
        {
            0,
            len(valid_stops) // 4,
            len(valid_stops) // 2,
            (3 * len(valid_stops)) // 4,
            len(valid_stops) - 1,
        }
    )

    best_segments = None
    best_score = float("inf")

    for candidate in candidates:
        start_pt = candidate["startPt"]
        end_pt = candidate["endPt"]
        flat_pts = candidate["flatPoints"]

        forward_endpoint_err = (
            haversine_meters(first_stop["lat"], first_stop["lng"], start_pt[0], start_pt[1])
            + haversine_meters(last_stop["lat"], last_stop["lng"], end_pt[0], end_pt[1])
        ) / 2.0

        reverse_endpoint_err = (
            haversine_meters(first_stop["lat"], first_stop["lng"], end_pt[0], end_pt[1])
            + haversine_meters(last_stop["lat"], last_stop["lng"], start_pt[0], start_pt[1])
        ) / 2.0

        if forward_endpoint_err > 1200.0 and reverse_endpoint_err > 1200.0:
            continue

        sample_dists = [
            min_distance_to_points_meters(valid_stops[i]["lat"], valid_stops[i]["lng"], flat_pts)
            for i in sample_indices
        ]
        avg_sample_dist = sum(sample_dists) / len(sample_dists)
        if avg_sample_dist > 350.0:
            continue

        score = forward_endpoint_err + avg_sample_dist * 1.5
        if score < best_score:
            best_score = score
            best_segments = candidate["segments"]

    return best_segments


def fetch_public_holidays(session: requests.Session) -> dict[str, str]:
    holidays: dict[str, str] = {}
    try:
        payload = fetch_json_with_retry(session, HOLIDAY_1823_TC_JSON_URL, timeout=20, max_attempts=3)
        calendars = payload.get("vcalendar", [])
        for calendar in calendars:
            for event in calendar.get("vevent", []):
                dtstart = event.get("dtstart")
                raw_date = dtstart[0] if isinstance(dtstart, list) and dtstart else str(dtstart or "")
                summary = (event.get("summary") or "").strip()
                if len(raw_date) >= 8 and raw_date[:8].isdigit():
                    iso_date = f"{raw_date[0:4]}-{raw_date[4:6]}-{raw_date[6:8]}"
                    holidays[iso_date] = summary
        if holidays:
            return dict(sorted(holidays.items()))
    except Exception as exc:
        print(f"[WARN] 1823 tc.json failed ({exc}), falling back to tc.ics")

    try:
        ics_text = fetch_bytes_with_retry(session, HOLIDAY_1823_TC_ICS_URL, timeout=20, max_attempts=3).decode(
            "utf-8-sig", errors="ignore"
        )
        current_date = None
        current_summary = ""
        for line in ics_text.splitlines():
            stripped = line.strip()
            if stripped == "BEGIN:VEVENT":
                current_date = None
                current_summary = ""
            elif stripped.startswith("DTSTART"):
                value = stripped.split(":", 1)[-1].strip()
                if len(value) >= 8 and value[:8].isdigit():
                    current_date = f"{value[0:4]}-{value[4:6]}-{value[6:8]}"
            elif stripped.startswith("SUMMARY:"):
                current_summary = stripped.split(":", 1)[-1].strip()
            elif stripped == "END:VEVENT" and current_date:
                holidays[current_date] = current_summary
    except Exception as exc:
        print(f"[WARN] 1823 tc.ics fallback failed: {exc}")

    return dict(sorted(holidays.items()))


def fetch_td_route_bus_xml(session: requests.Session) -> dict:
    print("[STEP] Fetching Transport Department ROUTE_BUS.xml...")
    xml_bytes = fetch_bytes_with_retry(session, TD_ROUTE_BUS_XML_URL, timeout=60, max_attempts=4)
    root = ET.fromstring(xml_bytes)

    route_metadata_by_id: dict[str, dict] = {}
    route_ids_by_number: dict[str, list[str]] = defaultdict(list)
    company_codes_by_route: dict[str, set[str]] = defaultdict(set)

    for element in root.findall("ROUTE"):
        route_id = (element.findtext("ROUTE_ID") or "").strip()
        company_code = (element.findtext("COMPANY_CODE") or "").strip().upper()
        route_name = (element.findtext("ROUTE_NAMEE") or element.findtext("ROUTE_NAMEC") or "").strip().upper()
        if not route_id or not route_name:
            continue

        full_fare = parse_float(element.findtext("FULL_FARE"))
        journey_time_raw = (element.findtext("JOURNEY_TIME") or "").strip()
        journey_time = int(journey_time_raw) if journey_time_raw.isdigit() else None
        special_type = (element.findtext("SPECIAL_TYPE") or "0").strip()

        record = {
            "routeId": route_id,
            "companyCode": company_code,
            "route": route_name,
            "fullFare": full_fare,
            "journeyTime": journey_time,
            "specialType": special_type,
            "startTc": (element.findtext("LOC_START_NAMEC") or "").strip(),
            "endTc": (element.findtext("LOC_END_NAMEC") or "").strip(),
        }
        route_metadata_by_id[route_id] = record
        route_ids_by_number[route_name].append(route_id)
        company_codes_by_route[route_name].add(company_code)

    print(f"[OK] Parsed {len(route_metadata_by_id)} bus route entries from ROUTE_BUS.xml")
    return {
        "byId": route_metadata_by_id,
        "idsByRoute": route_ids_by_number,
        "companiesByRoute": company_codes_by_route,
    }


def classify_gtfs_day_bucket(calendar_row: dict) -> str:
    mon_to_fri = all(calendar_row.get(day) == "1" for day in ("monday", "tuesday", "wednesday", "thursday", "friday"))
    sat = calendar_row.get("saturday") == "1"
    sun = calendar_row.get("sunday") == "1"
    if mon_to_fri and not sun:
        return "weekday"
    if sat and not mon_to_fri and not sun:
        return "saturday"
    if sun and not mon_to_fri:
        return "holiday"
    if mon_to_fri:
        return "weekday"
    if sat:
        return "saturday"
    return "holiday"


def hhmm_from_gtfs_time(raw_time: str) -> str:
    parts = (raw_time or "").strip().split(":")
    if len(parts) < 2:
        return ""
    return f"{parts[0].zfill(2)}:{parts[1].zfill(2)}"


def fetch_td_gtfs_enrichment(session: requests.Session, target_route_ids: set[str]) -> dict:
    print("[STEP] Fetching Transport Department gtfs.zip (fares & headways)...")
    zip_bytes = fetch_bytes_with_retry(session, TD_GTFS_ZIP_URL, timeout=120, max_attempts=4)

    gtfs_stops: dict[str, tuple[float, float]] = {}
    service_day_bucket: dict[str, str] = {}
    trip_meta: dict[str, tuple[str, str, str]] = {}
    route_dir_stops: dict[tuple[str, str], list[tuple[int, str]]] = defaultdict(list)
    raw_headways: dict[tuple[str, str, str], list[tuple[str, str, int]]] = defaultdict(list)
    fare_price_by_id: dict[str, float] = {}
    origin_dest_prices: dict[tuple[str, str], list[float]] = defaultdict(list)

    with zipfile.ZipFile(io.BytesIO(zip_bytes)) as archive:
        names = set(archive.namelist())

        if "stops.txt" in names:
            with archive.open("stops.txt") as fh:
                reader = csv.DictReader(io.TextIOWrapper(fh, encoding="utf-8-sig"))
                for row in reader:
                    stop_id = (row.get("stop_id") or "").strip()
                    lat = parse_float(row.get("stop_lat"))
                    lng = parse_float(row.get("stop_lon"))
                    if stop_id and lat is not None and lng is not None:
                        gtfs_stops[stop_id] = (lat, lng)

        if "calendar.txt" in names:
            with archive.open("calendar.txt") as fh:
                reader = csv.DictReader(io.TextIOWrapper(fh, encoding="utf-8-sig"))
                for row in reader:
                    service_id = (row.get("service_id") or "").strip()
                    if service_id:
                        service_day_bucket[service_id] = classify_gtfs_day_bucket(row)

        if "trips.txt" in names:
            with archive.open("trips.txt") as fh:
                reader = csv.DictReader(io.TextIOWrapper(fh, encoding="utf-8-sig"))
                for row in reader:
                    route_id = (row.get("route_id") or "").strip()
                    if route_id not in target_route_ids:
                        continue
                    trip_id = (row.get("trip_id") or "").strip()
                    service_id = (row.get("service_id") or "").strip()
                    parts = trip_id.split("-")
                    route_seq = parts[1] if len(parts) >= 2 and parts[1] in ("1", "2") else "1"
                    trip_meta[trip_id] = (route_id, route_seq, service_id)

        if "frequencies.txt" in names:
            with archive.open("frequencies.txt") as fh:
                reader = csv.DictReader(io.TextIOWrapper(fh, encoding="utf-8-sig"))
                for row in reader:
                    trip_id = (row.get("trip_id") or "").strip()
                    meta = trip_meta.get(trip_id)
                    if not meta:
                        continue
                    route_id, route_seq, service_id = meta
                    bucket = service_day_bucket.get(service_id, "weekday")
                    start_hhmm = hhmm_from_gtfs_time(row.get("start_time", ""))
                    end_hhmm = hhmm_from_gtfs_time(row.get("end_time", ""))
                    headway_secs_raw = (row.get("headway_secs") or "").strip()
                    if not start_hhmm or not headway_secs_raw.isdigit():
                        continue
                    headway_mins = max(1, round(int(headway_secs_raw) / 60))
                    raw_headways[(route_id, route_seq, bucket)].append((start_hhmm, end_hhmm, headway_mins))

        seen_route_dir_trip: dict[tuple[str, str], str] = {}
        for trip_id, (route_id, route_seq, _) in trip_meta.items():
            key = (route_id, route_seq)
            if key not in seen_route_dir_trip:
                seen_route_dir_trip[key] = trip_id
        sample_trip_ids = set(seen_route_dir_trip.values())

        if "stop_times.txt" in names and sample_trip_ids:
            with archive.open("stop_times.txt") as fh:
                reader = csv.DictReader(io.TextIOWrapper(fh, encoding="utf-8-sig"))
                for row in reader:
                    trip_id = (row.get("trip_id") or "").strip()
                    if trip_id not in sample_trip_ids:
                        continue
                    route_id, route_seq, _ = trip_meta[trip_id]
                    stop_id = (row.get("stop_id") or "").strip()
                    seq_raw = (row.get("stop_sequence") or "0").strip()
                    seq = int(seq_raw) if seq_raw.isdigit() else 0
                    route_dir_stops[(route_id, route_seq)].append((seq, stop_id))

        if "fare_attributes.txt" in names:
            with archive.open("fare_attributes.txt") as fh:
                reader = csv.DictReader(io.TextIOWrapper(fh, encoding="utf-8-sig"))
                for row in reader:
                    fare_id = (row.get("fare_id") or "").strip()
                    price = parse_float(row.get("price"))
                    if fare_id and price is not None:
                        fare_price_by_id[fare_id] = price

        if "fare_rules.txt" in names and fare_price_by_id:
            with archive.open("fare_rules.txt") as fh:
                reader = csv.DictReader(io.TextIOWrapper(fh, encoding="utf-8-sig"))
                for row in reader:
                    route_id = (row.get("route_id") or "").strip()
                    if route_id not in target_route_ids:
                        continue
                    fare_id = (row.get("fare_id") or "").strip()
                    origin_id = (row.get("origin_id") or "").strip()
                    price = fare_price_by_id.get(fare_id)
                    if origin_id and price is not None:
                        origin_dest_prices[(route_id, origin_id)].append(price)

    for key in route_dir_stops:
        route_dir_stops[key].sort(key=lambda item: item[0])

    headways_by_route_dir: dict[tuple[str, str], dict[str, list[list]]] = defaultdict(
        lambda: {"weekday": [], "saturday": [], "holiday": []}
    )
    for (route_id, route_seq, bucket), slots in raw_headways.items():
        deduped = sorted(set(slots), key=lambda item: (item[0], item[1], item[2]))
        headways_by_route_dir[(route_id, route_seq)][bucket] = [
            [start_t, end_t, mins] for start_t, end_t, mins in deduped
        ]

    section_fares_by_route: dict[str, dict[str, tuple[float, bool]]] = defaultdict(dict)
    for (route_id, origin_stop_id), prices in origin_dest_prices.items():
        max_price = max(prices)
        min_price = min(prices)
        has_two_way_section = (max_price - min_price) >= 0.1
        section_fares_by_route[route_id][origin_stop_id] = (max_price, has_two_way_section)

    print(
        f"[OK] GTFS parsed: {len(gtfs_stops)} stops, "
        f"{len(headways_by_route_dir)} route-dir headways, "
        f"{len(section_fares_by_route)} routes with section fares"
    )
    return {
        "stops": gtfs_stops,
        "routeDirStops": route_dir_stops,
        "headways": headways_by_route_dir,
        "sectionFares": section_fares_by_route,
    }


def fetch_kmb_static_data(session: requests.Session) -> dict:
    print("[STEP] Fetching KMB/LWB routes, stops, and route-stops...")
    routes_payload = fetch_json_with_retry(session, f"{KMB_API_BASE}/route/", timeout=45)
    stops_payload = fetch_json_with_retry(session, f"{KMB_API_BASE}/stop", timeout=45)
    route_stops_payload = fetch_json_with_retry(session, f"{KMB_API_BASE}/route-stop", timeout=60)

    stops_by_id: dict[str, dict] = {}
    for row in stops_payload.get("data", []):
        stop_id = (row.get("stop") or "").strip()
        if not stop_id:
            continue
        name_tc, pole_tc = clean_stop_name_and_pole(row.get("name_tc", ""))
        name_en, pole_en = clean_stop_name_and_pole(row.get("name_en", ""))
        stops_by_id[stop_id] = {
            "stop": stop_id,
            "nameTc": name_tc,
            "nameEn": name_en,
            "poleCode": pole_tc or pole_en,
            "lat": round_coord(parse_float(row.get("lat"))),
            "lng": round_coord(parse_float(row.get("long"))),
        }

    stops_by_route_variant: dict[tuple[str, str, str], list[tuple[int, str]]] = defaultdict(list)
    for row in route_stops_payload.get("data", []):
        route_code = (row.get("route") or "").strip().upper()
        bound = (row.get("bound") or "").strip().upper()
        service_type = str(row.get("service_type") or "1").strip()
        seq_raw = str(row.get("seq") or "0").strip()
        stop_id = (row.get("stop") or "").strip()
        if route_code and bound in ("O", "I") and stop_id and seq_raw.isdigit():
            stops_by_route_variant[(route_code, bound, service_type)].append((int(seq_raw), stop_id))

    for key in stops_by_route_variant:
        stops_by_route_variant[key].sort(key=lambda item: item[0])

    routes_by_key: dict[tuple[str, str, str], dict] = {}
    for row in routes_payload.get("data", []):
        route_code = (row.get("route") or "").strip().upper()
        bound = (row.get("bound") or "").strip().upper()
        service_type = str(row.get("service_type") or "1").strip()
        key = (route_code, bound, service_type)
        if not route_code or bound not in ("O", "I"):
            continue
        if key not in stops_by_route_variant:
            continue
        routes_by_key[key] = {
            "route": route_code,
            "bound": bound,
            "serviceType": service_type,
            "origTc": (row.get("orig_tc") or "").strip(),
            "origEn": (row.get("orig_en") or "").strip(),
            "destTc": (row.get("dest_tc") or "").strip(),
            "destEn": (row.get("dest_en") or "").strip(),
            "stops": stops_by_route_variant[key],
        }

    print(f"[OK] KMB/LWB loaded: {len(routes_by_key)} route variants, {len(stops_by_id)} stops")
    return {"routes": routes_by_key, "stops": stops_by_id}


def fetch_ctb_static_data(session: requests.Session) -> dict:
    print("[STEP] Fetching Citybus (CTB) routes...")
    routes_payload = fetch_json_with_retry(session, f"{CTB_API_BASE}/route/CTB", timeout=45)
    raw_routes = routes_payload.get("data", [])

    route_info_by_code: dict[str, dict] = {}
    for row in raw_routes:
        route_code = (row.get("route") or "").strip().upper()
        if route_code:
            route_info_by_code[route_code] = {
                "route": route_code,
                "origTc": (row.get("orig_tc") or "").strip(),
                "origEn": (row.get("orig_en") or "").strip(),
                "destTc": (row.get("dest_tc") or "").strip(),
                "destEn": (row.get("dest_en") or "").strip(),
            }

    print(f"[STEP] Fetching Citybus route-stop lists for {len(route_info_by_code)} routes...")
    direction_tasks = [
        (route_code, bound, dir_slug)
        for route_code in route_info_by_code
        for bound, dir_slug in (("O", "outbound"), ("I", "inbound"))
    ]

    def fetch_one_route_direction(task: tuple[str, str, str]) -> tuple[str, str, list[tuple[int, str]]]:
        route_code, bound, dir_slug = task
        url = f"{CTB_API_BASE}/route-stop/CTB/{route_code}/{dir_slug}"
        try:
            payload = fetch_json_with_retry(session, url, timeout=20, max_attempts=3)
            rows = payload.get("data", [])
            parsed = []
            for item in rows:
                seq_val = item.get("seq")
                stop_id = (item.get("stop") or "").strip()
                if stop_id and str(seq_val).isdigit():
                    parsed.append((int(seq_val), stop_id))
            parsed.sort(key=lambda pair: pair[0])
            return route_code, bound, parsed
        except Exception:
            return route_code, bound, []

    ctb_routes: dict[tuple[str, str], dict] = {}
    unique_ctb_stop_ids: set[str] = set()

    with concurrent.futures.ThreadPoolExecutor(max_workers=CTB_FETCH_WORKERS) as executor:
        for route_code, bound, stop_pairs in executor.map(fetch_one_route_direction, direction_tasks):
            if not stop_pairs:
                continue
            info = route_info_by_code[route_code]
            orig_tc = info["origTc"] if bound == "O" else info["destTc"]
            orig_en = info["origEn"] if bound == "O" else info["destEn"]
            dest_tc = info["destTc"] if bound == "O" else info["origTc"]
            dest_en = info["destEn"] if bound == "O" else info["origEn"]
            ctb_routes[(route_code, bound)] = {
                "route": route_code,
                "bound": bound,
                "serviceType": "1",
                "origTc": orig_tc,
                "origEn": orig_en,
                "destTc": dest_tc,
                "destEn": dest_en,
                "stops": stop_pairs,
            }
            for _, stop_id in stop_pairs:
                unique_ctb_stop_ids.add(stop_id)

    print(f"[STEP] Fetching {len(unique_ctb_stop_ids)} Citybus stop details...")
    stops_by_id: dict[str, dict] = {}

    def fetch_one_ctb_stop(stop_id: str) -> tuple[str, dict | None]:
        url = f"{CTB_API_BASE}/stop/{stop_id}"
        try:
            payload = fetch_json_with_retry(session, url, timeout=20, max_attempts=3)
            data = payload.get("data") or {}
            if not data:
                return stop_id, None
            name_tc, pole_tc = clean_stop_name_and_pole(data.get("name_tc", ""))
            name_en, pole_en = clean_stop_name_and_pole(data.get("name_en", ""))
            return stop_id, {
                "stop": stop_id,
                "nameTc": name_tc,
                "nameEn": name_en,
                "poleCode": pole_tc or pole_en,
                "lat": round_coord(parse_float(data.get("lat"))),
                "lng": round_coord(parse_float(data.get("long"))),
            }
        except Exception:
            return stop_id, None

    with concurrent.futures.ThreadPoolExecutor(max_workers=CTB_FETCH_WORKERS) as executor:
        for stop_id, stop_record in executor.map(fetch_one_ctb_stop, sorted(unique_ctb_stop_ids)):
            if stop_record and stop_record["lat"] is not None and stop_record["lng"] is not None:
                stops_by_id[stop_id] = stop_record

    print(f"[OK] Citybus loaded: {len(ctb_routes)} route-directions, {len(stops_by_id)} valid stops")
    return {"routes": ctb_routes, "stops": stops_by_id}


def determine_kmb_family_operator(route_code: str, td_companies_by_route: dict[str, set[str]]) -> str:
    td_codes = td_companies_by_route.get(route_code, set())
    if any("LWB" in code for code in td_codes) and not any("KMB" in code for code in td_codes):
        return "lwb"
    if re.match(r"^(A3|A4|E3|E4|NA3|NA4|N3|N4|R3|R4|S64|S65|X3|X4)", route_code):
        if not td_codes:
            return "lwb"
    return "kmb"


def score_direction_alignment(
    kmb_stop_pairs: list[tuple[int, str]],
    ctb_stop_pairs: list[tuple[int, str]],
    kmb_stops: dict[str, dict],
    ctb_stops: dict[str, dict],
) -> tuple[float, float]:
    kmb_coords = [
        (kmb_stops[sid]["lat"], kmb_stops[sid]["lng"])
        for _, sid in kmb_stop_pairs
        if sid in kmb_stops and kmb_stops[sid]["lat"] is not None
    ]
    ctb_coords = [
        (ctb_stops[sid]["lat"], ctb_stops[sid]["lng"])
        for _, sid in ctb_stop_pairs
        if sid in ctb_stops and ctb_stops[sid]["lat"] is not None
    ]
    if not kmb_coords or not ctb_coords:
        return 0.0, float("inf")

    matched = 0
    for lat1, lng1 in kmb_coords:
        if any(haversine_meters(lat1, lng1, lat2, lng2) <= 150.0 for lat2, lng2 in ctb_coords):
            matched += 1
    overlap_ratio = matched / max(1, len(kmb_coords))
    endpoint_dist = (
        haversine_meters(kmb_coords[0][0], kmb_coords[0][1], ctb_coords[0][0], ctb_coords[0][1])
        + haversine_meters(kmb_coords[-1][0], kmb_coords[-1][1], ctb_coords[-1][0], ctb_coords[-1][1])
    ) / 2.0
    return overlap_ratio, endpoint_dist


def pair_joint_stops(
    kmb_stop_pairs: list[tuple[int, str]],
    ctb_stop_pairs: list[tuple[int, str]],
    kmb_stops: dict[str, dict],
    ctb_stops: dict[str, dict],
) -> list[dict]:
    merged_stops = []
    ctb_cursor = 0
    used_ctb_indices: set[int] = set()

    for seq_idx, (kmb_seq, kmb_stop_id) in enumerate(kmb_stop_pairs, start=1):
        kmb_stop = kmb_stops.get(kmb_stop_id)
        if not kmb_stop:
            continue

        best_ctb_idx = None
        best_distance = JOINT_STOP_MAX_DISTANCE_METERS + 1.0
        search_end = min(len(ctb_stop_pairs), ctb_cursor + 8)

        for idx in range(max(0, ctb_cursor - 2), search_end):
            if idx in used_ctb_indices:
                continue
            _, ctb_stop_id = ctb_stop_pairs[idx]
            ctb_stop = ctb_stops.get(ctb_stop_id)
            if not ctb_stop:
                continue
            dist = haversine_meters(kmb_stop["lat"], kmb_stop["lng"], ctb_stop["lat"], ctb_stop["lng"])
            if dist <= JOINT_STOP_MAX_DISTANCE_METERS and dist < best_distance:
                best_distance = dist
                best_ctb_idx = idx

        if best_ctb_idx is None:
            for idx, (_, ctb_stop_id) in enumerate(ctb_stop_pairs):
                if idx in used_ctb_indices:
                    continue
                ctb_stop = ctb_stops.get(ctb_stop_id)
                if not ctb_stop:
                    continue
                dist = haversine_meters(kmb_stop["lat"], kmb_stop["lng"], ctb_stop["lat"], ctb_stop["lng"])
                if dist <= JOINT_STOP_MAX_DISTANCE_METERS and dist < best_distance:
                    best_distance = dist
                    best_ctb_idx = idx

        matched_ctb_id = None
        matched_ctb_seq = None
        if best_ctb_idx is not None:
            used_ctb_indices.add(best_ctb_idx)
            matched_ctb_seq, matched_ctb_id = ctb_stop_pairs[best_ctb_idx]
            ctb_cursor = max(ctb_cursor, best_ctb_idx + 1)

        merged_stops.append(
            {
                "seq": seq_idx,
                "kmbStopId": kmb_stop_id,
                "kmbSeq": kmb_seq,
                "ctbStopId": matched_ctb_id,
                "ctbSeq": matched_ctb_seq,
                "nameTc": kmb_stop["nameTc"],
                "nameEn": kmb_stop["nameEn"],
                "poleCode": kmb_stop["poleCode"],
                "lat": kmb_stop["lat"],
                "lng": kmb_stop["lng"],
            }
        )

    return merged_stops


def match_td_and_gtfs_for_variant(
    route_code: str,
    operator_key: str,
    stops_list: list[dict],
    td_meta: dict,
    gtfs_data: dict,
) -> tuple[str | None, float | None, int | None, dict]:
    candidate_ids = td_meta["idsByRoute"].get(route_code, [])
    if not candidate_ids:
        return None, None, None, {"weekday": [], "saturday": [], "holiday": []}

    def company_matches(company_code: str) -> bool:
        if operator_key == "joint":
            return "+" in company_code or company_code in ("KMB", "LWB", "CTB")
        if operator_key == "ctb":
            return "CTB" in company_code
        if operator_key == "lwb":
            return "LWB" in company_code
        return "KMB" in company_code

    filtered_ids = [
        rid for rid in candidate_ids if company_matches(td_meta["byId"][rid]["companyCode"])
    ] or candidate_ids

    best_route_id = filtered_ids[0]
    best_route_seq = "1"
    best_score = float("inf")

    if stops_list:
        first_stop = stops_list[0]
        last_stop = stops_list[-1]
        for rid in filtered_ids:
            for rseq in ("1", "2"):
                gtfs_pairs = gtfs_data["routeDirStops"].get((rid, rseq))
                if not gtfs_pairs:
                    continue
                first_coord = gtfs_data["stops"].get(gtfs_pairs[0][1])
                last_coord = gtfs_data["stops"].get(gtfs_pairs[-1][1])
                if not first_coord or not last_coord:
                    continue
                dist = (
                    haversine_meters(first_stop["lat"], first_stop["lng"], first_coord[0], first_coord[1])
                    + haversine_meters(last_stop["lat"], last_stop["lng"], last_coord[0], last_coord[1])
                ) / 2.0
                if dist < best_score:
                    best_score = dist
                    best_route_id = rid
                    best_route_seq = rseq

    td_record = td_meta["byId"][best_route_id]
    full_fare = td_record["fullFare"]
    journey_time = td_record["journeyTime"]
    headways = gtfs_data["headways"].get((best_route_id, best_route_seq), {"weekday": [], "saturday": [], "holiday": []})

    section_map = gtfs_data["sectionFares"].get(best_route_id, {})
    if section_map:
        gtfs_fare_stops = [
            (gtfs_data["stops"][sid][0], gtfs_data["stops"][sid][1], price_info)
            for sid, price_info in section_map.items()
            if sid in gtfs_data["stops"]
        ]
        last_known_fare = full_fare
        for stop_item in stops_list:
            closest_price = None
            closest_two_way = False
            min_dist = GTFS_STOP_MAX_DISTANCE_METERS + 1.0
            for glat, glng, (price_val, two_way) in gtfs_fare_stops:
                dist = haversine_meters(stop_item["lat"], stop_item["lng"], glat, glng)
                if dist <= GTFS_STOP_MAX_DISTANCE_METERS and dist < min_dist:
                    min_dist = dist
                    closest_price = price_val
                    closest_two_way = two_way
            if closest_price is not None:
                last_known_fare = closest_price
                stop_item["fare"] = format_price(closest_price)
                if closest_two_way:
                    stop_item["twoWaySection"] = True
            elif last_known_fare is not None:
                stop_item["fare"] = format_price(last_known_fare)
    elif full_fare is not None:
        formatted_full = format_price(full_fare)
        for stop_item in stops_list:
            stop_item["fare"] = formatted_full

    return best_route_id, full_fare, journey_time, headways


def build_all_data():
    start_time = time.time()
    session = create_http_session()

    OUTPUT_ROUTES_DIR.mkdir(parents=True, exist_ok=True)
    for stale_file in OUTPUT_ROUTES_DIR.glob("*.json"):
        stale_file.unlink()

    holidays = fetch_public_holidays(session)
    td_meta = fetch_td_route_bus_xml(session)
    csdi_data = fetch_csdi_bus_waypoints(session)
    kmb_data = fetch_kmb_static_data(session)
    ctb_data = fetch_ctb_static_data(session)

    relevant_td_route_ids = {
        rid
        for rid, rec in td_meta["byId"].items()
        if any(code in rec["companyCode"] for code in ("KMB", "LWB", "CTB"))
    }
    gtfs_data = fetch_td_gtfs_enrichment(session, relevant_td_route_ids)

    kmb_routes_grouped: dict[str, dict[str, list[dict]]] = defaultdict(lambda: defaultdict(list))
    for (_, _, _), rec in kmb_data["routes"].items():
        kmb_routes_grouped[rec["route"]][rec["bound"]].append(rec)

    ctb_routes_grouped: dict[str, dict[str, dict]] = defaultdict(dict)
    for (_, _), rec in ctb_data["routes"].items():
        ctb_routes_grouped[rec["route"]][rec["bound"]] = rec

    all_route_numbers = sorted(set(kmb_routes_grouped.keys()) | set(ctb_routes_grouped.keys()), key=route_sort_key)

    routes_summary = []
    stops_registry: dict[str, list] = {}
    stop_routes_map: dict[str, list] = defaultdict(list)
    operator_counts = defaultdict(int)
    variants_total = 0
    variants_with_waypoints = 0

    def register_stop_for_index(
        stop_id: str,
        operator_tag: str,
        stop_item: dict,
        route_file: str,
        route_code: str,
        display_co: str,
        bound: str,
        service_type: str,
        seq_num: int,
        dest_tc: str,
        dest_en: str,
        fare_str: str,
    ):
        if stop_id not in stops_registry and stop_item["lat"] is not None and stop_item["lng"] is not None:
            stops_registry[stop_id] = [
                stop_id,
                operator_tag,
                stop_item["nameTc"],
                stop_item["nameEn"],
                stop_item["poleCode"],
                stop_item["lat"],
                stop_item["lng"],
            ]
        stop_routes_map[stop_id].append(
            [route_file, route_code, display_co, bound, service_type, seq_num, dest_tc, dest_en, fare_str]
        )

    for route_code in all_route_numbers:
        kmb_bounds = kmb_routes_grouped.get(route_code, {})
        ctb_bounds = ctb_routes_grouped.get(route_code, {})

        is_joint_candidate = bool(kmb_bounds and ctb_bounds)
        matched_ctb_bounds_for_kmb: dict[str, str] = {}

        if is_joint_candidate:
            for kmb_bound, variants in kmb_bounds.items():
                primary_kmb = sorted(variants, key=lambda v: int(v["serviceType"]) if v["serviceType"].isdigit() else 99)[0]
                best_ctb_bound = None
                best_overlap = 0.0
                best_endpoint_dist = float("inf")

                for ctb_bound, ctb_rec in ctb_bounds.items():
                    overlap, endpoint_dist = score_direction_alignment(
                        primary_kmb["stops"], ctb_rec["stops"], kmb_data["stops"], ctb_data["stops"]
                    )
                    if (overlap >= 0.45 or endpoint_dist <= 650.0) and (
                        overlap > best_overlap or (overlap == best_overlap and endpoint_dist < best_endpoint_dist)
                    ):
                        best_overlap = overlap
                        best_endpoint_dist = endpoint_dist
                        best_ctb_bound = ctb_bound

                if best_ctb_bound is not None:
                    matched_ctb_bounds_for_kmb[kmb_bound] = best_ctb_bound

        consumed_ctb_bounds = set(matched_ctb_bounds_for_kmb.values())
        is_joint_route = bool(matched_ctb_bounds_for_kmb)

        if kmb_bounds:
            kmb_family_co = determine_kmb_family_operator(route_code, td_meta["companiesByRoute"])
            operator_key = "joint" if is_joint_route else kmb_family_co
            display_co = f"{kmb_family_co}+ctb" if is_joint_route else kmb_family_co
            route_filename = safe_route_filename(operator_key, route_code)

            directions_payload = {}
            for bound in ("O", "I"):
                variants = kmb_bounds.get(bound)
                if not variants:
                    continue
                sorted_variants = sorted(
                    variants, key=lambda v: int(v["serviceType"]) if v["serviceType"].isdigit() else 99
                )
                built_variants = []

                for variant in sorted_variants:
                    matched_ctb_bound = matched_ctb_bounds_for_kmb.get(bound)
                    if is_joint_route and matched_ctb_bound and variant["serviceType"] == "1":
                        ctb_rec = ctb_bounds[matched_ctb_bound]
                        stops_list = pair_joint_stops(
                            variant["stops"], ctb_rec["stops"], kmb_data["stops"], ctb_data["stops"]
                        )
                    else:
                        stops_list = []
                        for idx, (kmb_seq, sid) in enumerate(variant["stops"], start=1):
                            stop_obj = kmb_data["stops"].get(sid)
                            if not stop_obj:
                                continue
                            stops_list.append(
                                {
                                    "seq": idx,
                                    "kmbStopId": sid,
                                    "kmbSeq": kmb_seq,
                                    "ctbStopId": None,
                                    "ctbSeq": None,
                                    "nameTc": stop_obj["nameTc"],
                                    "nameEn": stop_obj["nameEn"],
                                    "poleCode": stop_obj["poleCode"],
                                    "lat": stop_obj["lat"],
                                    "lng": stop_obj["lng"],
                                }
                            )

                    if not stops_list:
                        continue

                    best_td_route_id, full_fare, journey_time, headways = match_td_and_gtfs_for_variant(
                        route_code, operator_key, stops_list, td_meta, gtfs_data
                    )
                    waypoints = match_csdi_waypoints_for_variant(
                        route_code, operator_key, best_td_route_id, stops_list, csdi_data
                    )
                    variants_total += 1
                    if waypoints:
                        variants_with_waypoints += 1

                    circular = is_circular_destination(variant["destTc"], variant["destEn"])

                    variant_payload = {
                        "serviceType": variant["serviceType"],
                        "origTc": variant["origTc"],
                        "origEn": variant["origEn"],
                        "destTc": variant["destTc"],
                        "destEn": variant["destEn"],
                        "fullFare": format_price(full_fare),
                        "journeyTime": journey_time,
                        "circular": circular,
                        "ctbBound": matched_ctb_bound if is_joint_route else None,
                        "stops": stops_list,
                        "headways": headways,
                    }
                    if waypoints:
                        variant_payload["waypoints"] = waypoints

                    built_variants.append(variant_payload)

                    if variant["serviceType"] == sorted_variants[0]["serviceType"]:
                        for st in stops_list:
                            fare_str = st.get("fare", format_price(full_fare))
                            if st["kmbStopId"]:
                                register_stop_for_index(
                                    st["kmbStopId"],
                                    "kmb",
                                    st,
                                    route_filename,
                                    route_code,
                                    display_co,
                                    bound,
                                    variant["serviceType"],
                                    st["kmbSeq"],
                                    variant["destTc"],
                                    variant["destEn"],
                                    fare_str,
                                )
                            if st["ctbStopId"]:
                                register_stop_for_index(
                                    st["ctbStopId"],
                                    "ctb",
                                    st,
                                    route_filename,
                                    route_code,
                                    display_co,
                                    bound,
                                    variant["serviceType"],
                                    st["ctbSeq"],
                                    variant["destTc"],
                                    variant["destEn"],
                                    fare_str,
                                )

                if built_variants:
                    directions_payload[bound] = built_variants
                    primary = built_variants[0]
                    routes_summary.append(
                        {
                            "id": f"{operator_key}-{route_code}-{bound}",
                            "file": route_filename,
                            "route": route_code,
                            "co": display_co,
                            "bound": bound,
                            "origTc": primary["origTc"],
                            "origEn": primary["origEn"],
                            "destTc": primary["destTc"],
                            "destEn": primary["destEn"],
                            "fare": primary["fullFare"],
                            "jt": primary["journeyTime"],
                            "hasSpecial": len(built_variants) > 1,
                            "circular": primary["circular"],
                        }
                    )

            if directions_payload:
                operator_counts[operator_key] += 1
                route_doc = {
                    "route": route_code,
                    "co": display_co,
                    "directions": directions_payload,
                }
                (OUTPUT_ROUTES_DIR / route_filename).write_text(
                    json.dumps(route_doc, ensure_ascii=False, separators=(",", ":")),
                    encoding="utf-8",
                )

        remaining_ctb_bounds = {b: rec for b, rec in ctb_bounds.items() if b not in consumed_ctb_bounds}
        if remaining_ctb_bounds:
            route_filename = safe_route_filename("ctb", route_code)
            directions_payload = {}

            for bound in ("O", "I"):
                rec = remaining_ctb_bounds.get(bound)
                if not rec:
                    continue
                stops_list = []
                for idx, (ctb_seq, sid) in enumerate(rec["stops"], start=1):
                    stop_obj = ctb_data["stops"].get(sid)
                    if not stop_obj:
                        continue
                    stops_list.append(
                        {
                            "seq": idx,
                            "kmbStopId": None,
                            "kmbSeq": None,
                            "ctbStopId": sid,
                            "ctbSeq": ctb_seq,
                            "nameTc": stop_obj["nameTc"],
                            "nameEn": stop_obj["nameEn"],
                            "poleCode": stop_obj["poleCode"],
                            "lat": stop_obj["lat"],
                            "lng": stop_obj["lng"],
                        }
                    )

                if not stops_list:
                    continue

                best_td_route_id, full_fare, journey_time, headways = match_td_and_gtfs_for_variant(
                    route_code, "ctb", stops_list, td_meta, gtfs_data
                )
                waypoints = match_csdi_waypoints_for_variant(
                    route_code, "ctb", best_td_route_id, stops_list, csdi_data
                )
                variants_total += 1
                if waypoints:
                    variants_with_waypoints += 1

                circular = is_circular_destination(rec["destTc"], rec["destEn"])

                variant_doc = {
                    "serviceType": "1",
                    "origTc": rec["origTc"],
                    "origEn": rec["origEn"],
                    "destTc": rec["destTc"],
                    "destEn": rec["destEn"],
                    "fullFare": format_price(full_fare),
                    "journeyTime": journey_time,
                    "circular": circular,
                    "ctbBound": bound,
                    "stops": stops_list,
                    "headways": headways,
                }
                if waypoints:
                    variant_doc["waypoints"] = waypoints

                directions_payload[bound] = [variant_doc]

                for st in stops_list:
                    register_stop_for_index(
                        st["ctbStopId"],
                        "ctb",
                        st,
                        route_filename,
                        route_code,
                        "ctb",
                        bound,
                        "1",
                        st["ctbSeq"],
                        rec["destTc"],
                        rec["destEn"],
                        st.get("fare", format_price(full_fare)),
                    )

                routes_summary.append(
                    {
                        "id": f"ctb-{route_code}-{bound}",
                        "file": route_filename,
                        "route": route_code,
                        "co": "ctb",
                        "bound": bound,
                        "origTc": rec["origTc"],
                        "origEn": rec["origEn"],
                        "destTc": rec["destTc"],
                        "destEn": rec["destEn"],
                        "fare": format_price(full_fare),
                        "jt": journey_time,
                        "hasSpecial": False,
                        "circular": circular,
                    }
                )

            if directions_payload:
                operator_counts["ctb"] += 1
                route_doc = {
                    "route": route_code,
                    "co": "ctb",
                    "directions": directions_payload,
                }
                (OUTPUT_ROUTES_DIR / route_filename).write_text(
                    json.dumps(route_doc, ensure_ascii=False, separators=(",", ":")),
                    encoding="utf-8",
                )

    routes_summary.sort(key=lambda item: (route_sort_key(item["route"]), item["co"], 0 if item["bound"] == "O" else 1))

    for stop_id in stop_routes_map:
        stop_routes_map[stop_id].sort(key=lambda entry: (route_sort_key(entry[1]), entry[2], entry[3]))

    hkt_now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=8)))
    meta_doc = {
        "updatedAt": hkt_now.isoformat(timespec="seconds"),
        "counts": {
            "kmb": operator_counts["kmb"],
            "lwb": operator_counts["lwb"],
            "ctb": operator_counts["ctb"],
            "joint": operator_counts["joint"],
            "totalRouteFiles": sum(operator_counts.values()),
            "totalRouteDirections": len(routes_summary),
            "totalStops": len(stops_registry),
            "waypointsMatched": variants_with_waypoints,
            "variantsTotal": variants_total,
        },
        "holidays": holidays,
    }

    (OUTPUT_DATA_DIR / "meta.json").write_text(
        json.dumps(meta_doc, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )
    (OUTPUT_DATA_DIR / "routes_summary.json").write_text(
        json.dumps(routes_summary, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )
    (OUTPUT_DATA_DIR / "stops_compact.json").write_text(
        json.dumps(list(stops_registry.values()), ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )
    (OUTPUT_DATA_DIR / "stop_routes_map.json").write_text(
        json.dumps(stop_routes_map, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )

    elapsed = time.time() - start_time
    print(
        f"[DONE] HKBus build finished in {elapsed:.1f}s | "
        f"KMB={operator_counts['kmb']}, LWB={operator_counts['lwb']}, "
        f"CTB={operator_counts['ctb']}, Joint={operator_counts['joint']}, "
        f"Stops={len(stops_registry)}, Waypoints={variants_with_waypoints}/{variants_total}"
    )


if __name__ == "__main__":
    build_all_data()
