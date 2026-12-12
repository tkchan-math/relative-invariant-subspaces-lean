"""Check the manuscript register against Lean and an optional local TeX source."""
from pathlib import Path
import argparse
import hashlib
import re
import sys

ROOT = Path(__file__).resolve().parents[1]

def check(ok, message):
    if not ok:
        sys.exit(message)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tex", type=Path, help="current local manuscript")
    args = ap.parse_args()
    ledger = (ROOT / "REFERENCES.md").read_text()
    root = (ROOT / "Relative.lean").read_text()
    proof = (ROOT / "PROOF_STATUS.md").read_text()
    rows = [list(map(str.strip, row.strip("|").split("|")))
            for row in proof.splitlines() if row.startswith("| " + chr(96))]
    modules = sorted((ROOT / "Relative").rglob("*.lean"))
    declared = set()
    theorems = set()
    for path in modules:
        mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        check("import " + mod in root.splitlines(), f"Module missing from root: {mod}")
        code = path.read_text()
        check("namespace Relative" in code.splitlines(), f"Unexpected namespace: {mod}")
        check(not re.search(r"(?m)^\s*(?:axiom|opaque)\s+|\b(?:sorry|admit)\b", code),
              f"Review unproved declaration in {mod}")
        for kind, name in re.findall(r"^(theorem|lemma|def|structure|inductive|abbrev)\s+(\S+)", code, re.M):
            declared.add(name)
            if kind in ("theorem", "lemma"):
                theorems.add(name)
    check(len(rows) == 15, "Expected 15 numbered entries. Review the inventory.")
    labels = []
    statuses = {}
    for row in rows:
        check(len(row) == 5, f"Invalid inventory row: {row}")
        label, number, status, names, comment = row
        labels.append(label.strip(chr(96)))
        check(status in {"Verified", "Verified modulo references", "Partially verified", "Unverified"}, f"Unknown status: {status}")
        statuses[status] = statuses.get(status, 0) + 1
        refs = set(re.findall(chr(96) + "([^" + chr(96) + "]+)" + chr(96), names))
        check(bool(refs) == (status != "Unverified"), f"Coverage mismatch: {label}")
        # The Lean environment audit checks fully qualified names separately.
        absent = {n for n in refs if n not in declared and n.split(".")[-1] not in declared}
        check(not absent, f"Missing Lean names in {label}: {absent}")
        if status == "Verified modulo references":
            links = re.findall(r"REFERENCES\.md#([a-z]+)", comment)
            check(len(links) == 1, f"Missing reference record for {label}")
            anchor = "## " + links[0].upper()
            check(anchor in ledger.splitlines(), f"Missing ledger heading for {label}")
            record = ledger.split("\n" + anchor + "\n", 1)[1].split("\n## ", 1)[0]
            check(number in record and "https://" in record, f"Review references for {label}")
        check(bool(comment and number), f"Incomplete row for {label}")
    check(len(set(labels)) == len(labels), "Repeated label in register")
    if args.tex:
        data = args.tex.read_bytes()
        tex = data.decode("utf-8")
        extracted = re.findall(r"\\begin\{(theorem|proposition|lemma|remark|corollary)\}\s*\\label\{([^}]+)\}", tex)
        check([label for _,label in extracted] == labels, "LaTeX labels changed. Review PROOF_STATUS.md")
        check(hashlib.sha256(data).hexdigest() in proof, "Manuscript content changed. Review coverage before updating the recorded SHA-256.")
        for (kind, label), row in zip(extracted, rows):
            check(row[1].startswith(kind.title() + " "), f"Statement kind changed for {label}")
        print("Manuscript hash and all numbered labels match.")
    else:
        print("No local TeX supplied. Checking the declaration register only.")
    print(f"{len(modules)} modules, {len(theorems)} explicit theorems, {len(labels)} numbered entries {statuses}")

if __name__ == "__main__":
    main()
