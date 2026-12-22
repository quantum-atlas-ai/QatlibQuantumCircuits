"""List a numbered batch or reproduce its frozen arXiv PDF bytes."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
CLI = "qatlas"
ARXIV = re.compile(r"(?:[a-z.-]+/\d{7}|\d{4}\.\d{4,5})")
HEX256 = re.compile(r"[0-9a-f]{64}")


def read(name):
    return json.loads((ROOT / "workflow" / name).read_text())


def read_metadata():
    index = ROOT / "metadata/papers.json"
    yield from json.loads(index.read_text(encoding="utf-8")).values()
    for path in (ROOT / "metadata/papers").glob("*.json"):
        yield json.loads(path.read_text(encoding="utf-8"))


def verify_reassigned(moved, records):
    """Prevent a historical citation from becoming a second implementation batch."""
    arxiv = {r["arxiv_id"] for r in moved}
    ids = {r["qatlas_id"] for r in moved}
    dois = {r["doi"].casefold().rstrip(".") for r in moved if r["doi"]}
    for rec in records:
        work = re.sub(r"v[0-9]+$", "", rec.get("arxiv_id") or "")
        doi = re.sub(r"^(?:https?://(?:dx[.])?doi[.]org/|doi: *)", "",
                     (rec.get("doi") or "").strip().casefold()).rstrip(".")
        if work in arxiv or rec.get("qatlas_id") in ids or doi in dois:
            raise ValueError(f"Transferred work belongs to another domain: {work or doi}")


def validate():
    intake = read("intake.json")
    roster = read("batch-roster.json")
    rows = intake["papers"]
    identities = [(r["assigned_field"], r["field_ordinal"], r["completion_batch"], r["arxiv_id"], r["qatlas_id"])
                  for r in rows]
    if hashlib.sha256(json.dumps(identities).encode()).hexdigest() != "5e1b5e8e38e65b48300108c60faa58e2969285436b0c2c4d0345dbcbf2d22404":
        raise ValueError("Historical identities or numbering changed")
    if len(rows) != intake["works"]:
        raise ValueError("Intake count differs from the frozen manifest")
    by_field = defaultdict(list)
    by_batch = defaultdict(list)
    for row in rows:
        if not ARXIV.fullmatch(row["arxiv_id"]) or not re.fullmatch(r"qa_[a-z0-9]+", row["qatlas_id"]):
            raise ValueError(f"Invalid paper identity {row}")
        by_field[row["assigned_field"]].append(row["field_ordinal"])
        by_batch[row["completion_batch"]].append(row)
    for key in ("arxiv_id", "qatlas_id"):
        if len({r[key] for r in rows}) != len(rows):
            raise ValueError(f"Duplicate {key} in intake")
    if Counter({k: len(v) for k, v in by_field.items()}) != Counter(intake["fields"]):
        raise ValueError("Field counts differ from the frozen manifest")
    if any(sorted(positions) != list(range(1, len(positions) + 1)) for positions in by_field.values()):
        raise ValueError("Each field must retain consecutive original ordinals")
    batches = intake["batches"]
    if list(by_batch) != list(range(1, intake["final_batch"])) or len(batches) != len(by_batch):
        raise ValueError("Paper batch numbers are not consecutive")
    for batch, members in zip(batches, by_batch.values()):
        if not 1 <= len(members) <= 8 or any(r["assigned_field"] != batch["field"] for r in members):
            raise ValueError(f"Mixed or invalid batch {batch['number']}")
        if batch["number"] != members[0]["completion_batch"] or batch["ordinals"] != [r["field_ordinal"] for r in members]:
            raise ValueError(f"Roster positions differ for batch {batch['number']}")

    # Preserve the historical manifest and close its transferred slots before selecting sources.
    archived = set(range(66, 79))
    moved = [r for r in rows if r["assigned_field"] == "A25"]
    if (len(moved) != 103 or intake["final_batch"] != 105 or
            {r["completion_batch"] for r in moved} != archived):
        raise ValueError("Expected A25 in historical batches 66–78")
    if any(r["assigned_field"] != "A25" for b in archived for r in by_batch[b]):
        raise ValueError("An archived batch contains another field")
    if any(r["batch"] in archived or r["field"] == "A25" for r in roster["papers"]):
        raise ValueError("A25 source locks belong to QatlibQuantumErrorCorrection")
    verify_reassigned(moved, read_metadata())
    for number in archived:
        del by_batch[number]
    rows = [r for r in rows if r["assigned_field"] != "A25"]
    intake = {**intake, "works": len(rows), "papers": rows,
              "fields": {k: v for k, v in intake["fields"].items() if k != "A25"},
              "batches": [b for b in batches if b["number"] not in archived],
              "archived_batches": sorted(archived)}

    locked_by_batch = defaultdict(list)
    registered = {r["arxiv_id"]: r for r in rows}
    locks = roster["papers"]
    if len({r["arxiv_id"] for r in locks}) != len(locks) or len({r["paper_id"] for r in locks}) != len(locks):
        raise ValueError("Duplicate frozen paper or Paper ID")
    for row in locks:
        key = row["arxiv_id"]
        version = row["source_version"]
        if not re.fullmatch(re.escape(key) + r"v[1-9]\d*", version):
            raise ValueError(f"Missing or incorrect version for {key}")
        if row["source_url"] != f"https://arxiv.org/pdf/{version}" or not HEX256.fullmatch(row["source_pdf_sha256"]):
            raise ValueError(f"Invalid source lock for {key}")
        listing = registered[key]
        expected = (listing["completion_batch"], listing["assigned_field"], listing["field_ordinal"], listing["qatlas_id"])
        if (row["batch"], row["field"], row["field_ordinal"], row["qatlas_id"]) != expected:
            raise ValueError(f"Selected paper disagrees with frozen intake: {key}")
        if not row["locator"].strip() or not row["target"].strip():
            raise ValueError(f"Missing proof-reading target for {key}")
        locked_by_batch[row["batch"]].append(row)
    for batch, entries in locked_by_batch.items():
        if {r["arxiv_id"] for r in entries} != {r["arxiv_id"] for r in by_batch[batch]}:
            raise ValueError(f"Partially populated frozen batch {batch}")
        if [r["read_order"] for r in entries] != list(range(1, len(entries) + 1)):
            raise ValueError(f"Frozen batch {batch} breaks the reading order")
    return intake, by_batch, locked_by_batch


def digest(path):
    if not path.is_file():
        return ""
    data = path.read_bytes()
    return hashlib.sha256(data).hexdigest() if data.startswith(b"%PDF-") else ""


def read_fixed_pdf(request, target):
    for attempt in range(3):
        try:
            with urlopen(request, timeout=45) as response, target.open("wb") as handle:
                shutil.copyfileobj(response, handle)
            return
        except (URLError, TimeoutError, ConnectionError) as error:
            if attempt == 2 or (isinstance(error, HTTPError) and error.code not in {429, 502, 503, 504}):
                raise
            time.sleep(2 ** attempt)


def download(paper, directory):
    version = paper["source_version"]
    filename = version.replace("/", "__") + ".pdf"
    target = directory / filename
    locked = paper["source_pdf_sha256"]
    if digest(target) == locked:
        return "verified cache"
    with tempfile.TemporaryDirectory(prefix="paper-", dir=directory) as temporary:
        root = Path(temporary)
        try:
            parsed = subprocess.run([CLI, "parser", version, "-o", root], capture_output=True, text=True, timeout=45)
            parser_state = f"parser exit {parsed.returncode}"
        except (OSError, subprocess.TimeoutExpired) as error:
            parser_state = f"optional parser unavailable ({type(error).__name__})"
        matches = [p for p in root.rglob("*.pdf") if digest(p) == locked]
        if len(matches) == 1:
            matches[0].replace(target)
            return "qatlas parser"
        fallback = root / "fixed-source.pdf"
        request = Request(paper["source_url"], headers={"User-Agent": "Qatlib domain source verification"})
        try:
            read_fixed_pdf(request, fallback)
        except OSError as error:
            raise ValueError(f"{version}: {parser_state}; fixed PDF request failed: {error}") from error
        actual = digest(fallback)
        if actual != locked:
            raise ValueError(f"{version}: expected SHA-256 {locked}, received {actual or 'invalid PDF'}")
        fallback.replace(target)
        return "fixed arXiv URL"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--list", action="store_true")
    mode.add_argument("--download", type=Path, metavar="DIRECTORY")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--batch", type=int, default=1)
    selection.add_argument("--latest", action="store_true", help="select the latest frozen batch")
    args = parser.parse_args()
    try:
        intake, batches, locked = validate()
        if args.check:
            print(f"INTAKE_OK works={intake['works']} batches={len(batches)} frozen={sum(map(len, locked.values()))}")
            return
        if args.latest and not locked:
            parser.error("there are no frozen batches")
        batch = max(locked) if args.latest else args.batch
        if batch in intake["archived_batches"]:
            parser.error(f"Archived A25 batch. Use QatlibQuantumErrorCorrection batch {batch + 27}")
        rows = locked.get(batch)
        if batch not in batches:
            parser.error(f"unknown paper batch {batch}")
        if args.list:
            if rows is None:
                for r in batches[batch]:
                    print(f'{r["assigned_field"]} #{r["field_ordinal"]}\t{r["arxiv_id"]}\t{r["title"]}\tversion pending')
            else:
                for r in rows:
                    print(f'{r["field"]} #{r["field_ordinal"]}\t{r["paper_id"]}\t{r["source_version"]}\t'
                          f'{r["qatlas_id"]}\t{r["source_pdf_sha256"]}\t{r["title"]}')
            return
        if rows is None:
            parser.error(f"batch {batch} has no frozen source versions")
        args.download.mkdir(parents=True, exist_ok=True)
        failures = []
        for row in rows:
            try:
                method = download(row, args.download)
                print(f'{row["source_version"]}\t{row["source_pdf_sha256"]}\t{method}', flush=True)
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                failures.append(str(error))
        if failures:
            parser.exit(1, "\n".join(failures) + "\n")
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
