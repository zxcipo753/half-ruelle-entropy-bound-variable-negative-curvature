"""Inspect Lean 4 export names, declarations and all requested roots."""
import json
import sys
from pathlib import Path
names = {0: ""}
roots = set(Path("evidence/roots.txt").read_text().splitlines())
seen = {}
extra = {"axiom": [], "opaque": []}
for line in sys.stdin.buffer:
    if line.startswith(b'{"in":'):
        r = json.loads(line)
        s = r.get("str", r.get("num"))
        parent = names[s["pre"]]
        names[r["in"]] = (parent + "." if parent else "") + str(s.get("str", s.get("i")))
    elif line.startswith((b'{"def":', b'{"thm":', b'{"axiom":', b'{"opaque":')):
        (kind, data), = json.loads(line).items()
        name = names[data["name"]]
        if "Ruelle" in name.split(".") and (data.get("unsafe") or data.get("isUnsafe")
                or data.get("safety") == "unsafe" or "value" not in data):
            raise ValueError(("unchecked declaration", name))
        if name in roots:
            seen[name] = kind
        if kind in extra:
            extra[kind].append(name)
            if "Ruelle" in name.split("."):
                raise ValueError((kind, name))
if set(seen) != roots or set(extra["axiom"]) != {"propext","Classical.choice","Quot.sound"}:
    raise ValueError((roots - set(seen), extra))
print(json.dumps(dict(project_axioms=0, project_opaques=0, roots=seen,
                     dependency_axioms=extra["axiom"], dependency_opaques=extra["opaque"]),
                 indent=2, sort_keys=True))
