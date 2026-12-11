"""Require every listed root to report only permitted foundation axioms."""
import re
import sys
from pathlib import Path
allowed = {"propext", "Classical.choice", "Quot.sound"}
roots = re.findall(r"^#print axioms (\S+)", Path("SemanticAudit/Contracts.lean").read_text(), re.M)
output = Path(sys.argv[1]).read_text()
for name in roots:
    # Lean's print format: 'name' depends on axioms: [a, b] or 'name' does not depend on any axioms
    match = re.search(r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    if not match:
        raise SystemExit("missing axiom report for " + name)
    axioms = {x.strip() for x in (match.group(1) or "").split(",") if x.strip()}
    if axioms - allowed:
        raise SystemExit(f"{name}: forbidden foundations {axioms - allowed}")
print(f"Checked {len(roots)} explicit theorem roots")
