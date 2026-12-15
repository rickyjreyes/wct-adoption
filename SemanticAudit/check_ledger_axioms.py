"""Require every declaration in SemanticAudit/CorrespondenceLedger.lean to report only permitted axioms."""
import re, sys
from pathlib import Path
allowed = {"propext", "Classical.choice", "Quot.sound"}
roots = re.findall(r"^#print axioms (\S+)", Path("SemanticAudit/CorrespondenceLedger.lean").read_text(), re.M)
output = Path(sys.argv[1]).read_text()
for name in roots:
    m = re.search(r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    if not m:
        raise SystemExit("missing axiom report for " + name)
    ax = {x.strip() for x in (m.group(1) or "").split(",") if x.strip()}
    if ax - allowed:
        raise SystemExit(f"{name}: forbidden foundations {ax - allowed}")
print(f"Checked {len(roots)} correspondence-ledger declarations")
