"""Check the exhaustive declaration audit produced by AllDeclarations.lean."""
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
text = Path(sys.argv[1]).read_text()
rows = re.findall(r"AUDIT (\w+) (\S+) : \[([^\]]*)\]", text)
count = re.search(r"AUDIT-COUNT (\d+)", text)
if not count or int(count.group(1)) != len(rows) or not rows:
    raise SystemExit("audit output incomplete")
bad = []
kinds = {}
for kind, name, axs in rows:
    kinds[kind] = kinds.get(kind, 0) + 1
    used = {a.strip() for a in axs.split(",") if a.strip()}
    if kind == "axiom" or used - allowed:
        bad.append((name, kind, sorted(used - allowed)))
if bad:
    for b in bad:
        print("FORBIDDEN", *b)
    raise SystemExit(1)
print(f"Audited {len(rows)} project declarations: {kinds}; theorems: {kinds.get('theorem', 0)}")
