"""Recheck the local source fingerprint, Lean proofs and saved premise sets."""
from pathlib import Path
import argparse
import hashlib
import subprocess
import tempfile
import os
import re
import sys

sys.stdout.reconfigure(encoding="utf-8")

root = Path(__file__).resolve().parent
for row in (root / "results/Bench.sha256").read_text().splitlines():
    expected_hash, name = row.split("  ")
    if hashlib.sha256((root / name).read_bytes().replace(b"\r\n", b"\n")).hexdigest() != expected_hash:
        raise SystemExit(f"Frozen comparison changed: {name}")
print("Frozen comparison hashes OK", flush=True)
parser = argparse.ArgumentParser()
parser.add_argument("--lean", default="lean")
args = parser.parse_args()
digest = hashlib.sha256((root / "docs/sources/2223781.pdf").read_bytes()).hexdigest()
if digest != "b9bec7947f6207e99805b231ebfa59516c866115eaf7f0d4839d20d9d92ae723":
    raise SystemExit("Source PDF changed")
def lean(file, build, *extra):
    run = subprocess.run([args.lean, *extra, str(Path("lean") / file)], cwd=root, encoding="utf-8",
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
    lean("Verdict.lean", build, "-o", str(Path(build) / "Verdict.olean"))
    strong = lean("Strong.lean", build, "-o", str(Path(build) / "Strong.olean"))
    lean("Necessity.lean", build, "-o", str(Path(build) / "Necessity.olean"))
    lean("PartialCase.lean", build)
    lean("Evidence.lean", build, "-o", str(Path(build) / "Evidence.olean"))
    print(*lean("Bench.lean", build, "-o", str(Path(build) / "Bench.olean")), sep="\n")
    print(*lean("ApplyBench.lean", build, "-o", str(Path(build) / "ApplyBench.olean")), sep="\n")
    print(*lean("Awareness.lean", build), sep="\n")
if review.pop() != "true" or review != (root / "results/ReviewResults.txt").read_text(encoding="utf-8-sig").splitlines():
    raise SystemExit("Review audit or saved results differ")
if len(review) != 25 or len({s.split(" | ")[0] for s in review}) != 25:
    raise SystemExit("Unexpected reviewed routes")
print("Review routes:", len(review), "Premise deletions:", sum(len(s.split(" ∧ ")) for s in review))
if strong != (root / "results/StrongResults.txt").read_text(encoding="utf-8-sig").splitlines():
    raise SystemExit("Strong-case output differs")
def items(s):
    return set() if s == "—" else set(s.split(" · "))

fixed, open_items, vetoes = set(), set(), set()
for before, after in zip(review, strong, strict=True):
    label, need = before.split(" | ")
    key, fact, law, cut = after.split(" | ")
    if key != label or items(fact) | items(law) != set(need.split(" ∧ ")[2:]):
        raise SystemExit(f"Unmatched premise in {label}")
    if not items(cut) or not items(cut) <= items(law) | {"중대성 3C"}:
        raise SystemExit(f"Unmatched veto in {label}")
    fixed.update(items(fact))
    open_items.update(items(law))
    vetoes.update(items(cut))
if fixed & open_items or (len(fixed),len(open_items),len(vetoes)) != (46,32,19):
    raise SystemExit("Strong-case partition changed")
print("All 25 routes checked. 46 favorable, 32 open, 19 vetoes in one minimal set.")
ev = (root / "lean/Evidence.lean").read_text(encoding="utf8")
doc = (root / "docs/EvidenceTable.md").read_text(encoding="utf8").splitlines()
grades = [(x, int(n)) for x, n in re.findall(r'^  \("([^"]+)", ([1-4])\)', ev, re.M)]
entries = [s.split(" | ") for s in doc if re.match(r"^\d+ \| ", s)]
if len(grades) != 53 or len(dict(grades)) != 53 or set(dict(grades[:46])) != fixed:
    raise SystemExit("Evidence coverage changed")
if [(r[2], " ABCD".index(r[1])) for r in entries] != grades:
    raise SystemExit("Evidence table differs")
indices = [s.split(" | ") for s in doc if re.match(r"^\d[A-E].*? \| [ABCD] \| ", s)]
if len(indices) != 25:
    raise SystemExit("Missing route grades")
for (key, grade, numbers), row in zip(indices, strong, strict=True):
    selected = [grades[int(i)-1] for i in numbers.split(", ")]
    if (key != row.split(" | ")[0] or set(x for x, _ in selected) & fixed != items(row.split(" | ")[1])
            or max(n for _, n in selected) != " ABCD".index(grade)):
        raise SystemExit(f"Bad evidence index for {key}")
print("Evidence: 53 inputs and 25 graded routes OK")
if lines != (root / "results/Results.txt").read_text(encoding="utf-8-sig").splitlines():
    raise SystemExit("Saved results differ")
if len(set(line.split(" | ")[0] for line in lines)) != 22 or len(lines) != 22:
    raise SystemExit("Unexpected route identifiers")
print("PDF fingerprint OK. Routes:", len(lines),
      "Premise deletions:", sum(len(s.split(" ∧ ")) for s in lines))

sources = set(re.findall(r"^([CSL]\d+) \|", (root / "docs/Authorities.md").read_text(encoding="utf8"), re.M))
table = (root / "docs/Premises.md").read_text(encoding="utf8").splitlines()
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
