"""Recheck the local source fingerprint, Lean proofs and saved premise sets."""
from pathlib import Path
import argparse
import hashlib
import subprocess
import tempfile
import os
import re

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--lean", default="lean")
args = parser.parse_args()
digest = hashlib.sha256((root / "sources/2223781.pdf").read_bytes()).hexdigest()
if digest != "b9bec7947f6207e99805b231ebfa59516c866115eaf7f0d4839d20d9d92ae723":
    raise SystemExit("Source PDF changed")
def lean(file, build, *extra):
    run = subprocess.run([args.lean, *extra, file], cwd=root, encoding="utf-8",
                         env={**os.environ, "LEAN_PATH": build},
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode or "warning:" in run.stdout:
        raise SystemExit(run.stdout)
    print(file, "OK", flush=True)
    return run.stdout.splitlines()

with tempfile.TemporaryDirectory() as build:
    lean("Impeachment.lean", build)
    lines = lean("Grounds.lean", build, "-o", str(Path(build) / "Grounds.olean"))
    review = lean("Review.lean", build, "-o", str(Path(build) / "Review.olean"))
    lean("Verdict.lean", build)
if review.pop() != "true" or review != (root / "ReviewResults.txt").read_text(encoding="utf-8-sig").splitlines():
    raise SystemExit("Review audit or saved results differ")
if len(review) != 25 or len({s.split(" | ")[0] for s in review}) != 25:
    raise SystemExit("Unexpected reviewed routes")
print("Review routes:", len(review), "Premise deletions:", sum(len(s.split(" ∧ ")) for s in review))
if lines != (root / "Results.txt").read_text(encoding="utf-8-sig").splitlines():
    raise SystemExit("Saved results differ")
if len(set(line.split(" | ")[0] for line in lines)) != 22 or len(lines) != 22:
    raise SystemExit("Unexpected route identifiers")
print("PDF fingerprint OK. Routes:", len(lines),
      "Premise deletions:", sum(len(s.split(" ∧ ")) for s in lines))

sources = set(re.findall(r"^([CSL]\d+) \|", (root / "Authorities.md").read_text(encoding="utf8"), re.M))
table = (root / "Premises.md").read_text(encoding="utf8").splitlines()
expected = {}
for line in lines:
    route, parts = line.split(" | ")
    for atom in parts.split(" ∧ ")[2:]:
        expected.setdefault(atom, []).append(route)
rows = [s.split(" | ") for s in table if re.match(r"^\d\d \|", s)]
if len(rows) != 62 or {r[2]:r[1].split(", ") for r in rows} != expected:
    raise SystemExit("Baseline mapping incomplete")
if any(not r[4] or not set(r[4].split()) <= sources for r in rows):
    raise SystemExit("Invalid authority reference")
groups = table[table.index("경로 | 중대성에서 남는 판단 | 파면 이익에서 남는 판단")+2:]
if sorted(k for g in groups if g for k in g.split(" | ")[0].split(", ")) != sorted(l.split(" | ")[0] for l in lines):
    raise SystemExit("Missing gravity assessment")
print("Premise mapping OK, including gravity and balancing")
