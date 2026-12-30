"""Check the axiom report and, when supplied, the six Comparator verdicts."""
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
config = json.loads((root / "comparator.json").read_text())
targets = set(config["theorem_names"])
expected = set(re.findall(r"^#print axioms (\S+)", (root / "scripts/Audit.lean").read_text(), re.M))
permitted = {"propext", "Classical.choice", "Quot.sound"}
if set(config["permitted_axioms"]) != permitted or not targets or not targets <= expected:
    sys.exit("Check the permitted axioms and coverage of the comparison targets.")
report = Path(sys.argv[1]).read_text()
found = {}
for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report):
    found[name] = {d.strip() for d in deps.split(",") if d.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", report):
    found[name] = set()
if set(found) != expected:
    sys.exit(f"Unexpected or missing axiom reports: {sorted(set(found) ^ expected)}")
for name, deps in found.items():
    if deps - permitted:
        sys.exit(f"{name} uses unexpected axioms {sorted(deps - permitted)}")
print(f"Checked the axiom dependencies of {len(expected)} declarations.")
if len(sys.argv) > 2:
    comparison = Path(sys.argv[2]).read_text().splitlines()
    for kernel in ("Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default"):
        if f"{kernel} kernel accepts the solution" not in comparison:
            sys.exit(f"No acceptance from {kernel}")
    if "Your solution is okay!" not in comparison:
        sys.exit("Missing final Comparator verdict.")
    print("All six kernel verdicts present.")
