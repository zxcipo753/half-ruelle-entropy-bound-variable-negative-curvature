"""Assemble the verification record from checked artifacts. Run after verify.sh's gates."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ev = Path("evidence")
def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def log(name):
    return (ev / (name + ".log")).read_text()

def require(test, reason):
    if not test:
        raise ValueError(reason)

def hashes(path):
    return {line.split()[1]: line.split()[0] for line in Path(path).read_text().splitlines()}

source = hashes("manuscript.sha256")
require(digest("verify.py") == source["verify.py"], "script mismatch")
finite = subprocess.check_output([sys.executable, "-I", "-B", "verify.py"])
(ev/"finite.log").write_bytes(finite)
require(b"PASS  57092 exact finite checks in 51 groups" in finite, "finite checks")
stages = {}
for line in log("stages").splitlines():
    name, rc, secs, cmd = line.split(" ", 3)
    require(int(rc) == 0 and name not in stages, line)
    stages[name] = dict(exit_code=int(rc), elapsed_seconds=int(secs), command=cmd,
                        log="evidence/"+name+".log", sha256=digest(ev/(name+".log")))
require(list(stages) == "build axioms statements leanchecker export paranoid nanoda compress".split(), "stages")
require("Build completed successfully" in log("build") and "warning:" not in log("build"), "build")
modules = ["Ruelle"] + ["Ruelle."+p.stem for p in sorted(Path("Ruelle").glob("*.lean"))]
require(set(modules) == set(re.findall(r"^replaying (\S+)", log("leanchecker"), re.M)), "replay")
roots = (ev/"roots.txt").read_text().splitlines()
thms = [line.split()[-1] for line in Path("Audit.lean").read_text().splitlines()[1:]]
require(len(set(roots)) == len(roots) and set(thms) <= set(roots), "roots")
for path in [Path("Audit.lean"),Path("Statements.lean"),Path("Ruelle.lean"),*Path("Ruelle").glob("*.lean")]:
    require(not re.search(r"\b(True|sorry|admit|axiom|opaque|native_decide|unsafe|structure|class|set_option)\b",path.read_text()), str(path))
allowed = {"propext","Classical.choice","Quot.sound"}
deps = {}
for line in log("axioms").splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
    require(m, line)
    deps[m[1]] = m[2].split(", ") if m[2] else []
require(list(deps) == thms and set().union(*deps.values()) == allowed,"axioms")
require(all(t in log("statements") for t in thms), "signatures")
require("Lean default kernel accepts the solution" in log("paranoid"),"paranoid")
n = re.search(r"Checked (\d+) declarations with no errors",log("nanoda"))
require(n and set(re.findall(r"^axiom ([\w.]+?)(?:\.\{|\s)", log("nanoda"), re.M)) == allowed, "nanoda")
meta = json.loads((ev/"metadata.json").read_text())["meta"]
require(meta["exporter"] == {"name":"lean4export","version":"3.1.0"} and meta["lean"]["version"]=="4.35.0","versions")
require(not Path("Ruelle.ndjson").exists() and "verified" in log("roundtrip"), "roundtrip")
for file in ["inputs","compressed"]:
    for p,h in hashes(ev/(file+".sha256")).items():
        require(digest(p) == h, p)
rev = json.loads(Path("lake-manifest.json").read_text())["packages"][0]["rev"]
require(rev in log("environment"), "mathlib")
config = json.loads(Path("nanoda.json").read_text())
require(config["unpermitted_axiom_hard_error"] is True and set(config["permitted_axioms"]) == allowed,"config")
exported = json.loads((ev/"declarations.json").read_text())["roots"]
require(set(thms) == {k for k,v in exported.items() if v == "thm"}, "theorem coverage")
required = {"Ruelle."+x for x in ["fixedOperatorKS","binaryFixedKS","operatorScore","interpolatedScore",
    "stripEstimate","rejectReverseOperatorScore","rejectReversePolydisk","rejectBanachRankOneReset",
    "positiveSeparation","dynamicalSeparation","totalDeficit"]}
require(required <= set(thms), "main results")
for name in ["fixedOperatorKS","operatorScore","interpolatedScore","stripEstimate"]:
    signature = re.split(r"^Ruelle[.]",log("statements").split("Ruelle."+name+" ",1)[1],maxsplit=1,flags=re.M)[0]
    require(all(token in signature for token in ["InnerProductSpace ℂ V","CompleteSpace V","IsPartition","ψ","(B","(U","(P"]), name)
    require("∃" not in signature and ("floorJ" in signature or "J" in signature), name)
require(not re.search(r"(?i)warning:|error:", "".join(log(k) for k in stages)), "diagnostics")
require(len(json.loads((ev/"options.json").read_text())) == len(modules), "options")
files = [Path(p) for p in """LICENSE README.md SCOPE.md scan_export.py manuscript.sha256 verify.py receipt.py verify.sh
lean-toolchain lake-manifest.json lakefile.toml nanoda.json Ruelle.lean Audit.lean Statements.lean Ruelle.ndjson.xz""".split()]
files += list(Path("Ruelle").glob("*.lean")) + list(ev.iterdir())
record = dict(title="The half-Ruelle entropy bound for quantum limits in variable negative curvature",
    bundle="L272", byline="Qian Peng and Peiwei Wu", authors=["Qian Peng","Peiwei Wu"],
    corresponding_author={"name":"Qian Peng","email":"qianpeng@student.unimelb.edu.au"}, doi="10.5281/zenodo.25679154", concept_doi="10.5281/zenodo.25679153",
    paper_complete=False, scope="Conditional fixed-operator Hilbert score and KS implication with explicit converse counterexamples. See SCOPE.md.",
    manuscript_sha256=source, mathlib_commit=rev, metadata=meta, modules=modules, theorem_count=len(thms),
    root_count=len(roots), roots=roots, axioms=sorted(allowed), theorem_axioms=deps,
    project_axioms=0, project_opaques=0, project_unsafe=0,
    lean_options=json.loads((ev/"options.json").read_text())["Ruelle.lean"],
    unpermitted_axiom_hard_error=True, independent_fidelity_review=False, gates_passed=4, gates={"cold_build":["build","axioms","statements"],"leanchecker":["leanchecker"],
        "export_replay":["export","paranoid"],"nanoda":["nanoda"]}, stages=stages,
    exported_declarations=int(n[1]), raw_export_sha256=hashes(ev/"export.sha256")["Ruelle.ndjson"],
    compressed_export_sha256=digest("Ruelle.ndjson.xz"), raw_export_removed=True,
    finite_checks={"checks":57092,"groups":51,"kind":"Python diagnostics"},
    files_sha256={str(p):digest(p) for p in sorted(files)})
out = Path("verification.json")
out.write_text(json.dumps(record, indent=2, ensure_ascii=False)+"\n")
Path("SHA256SUMS").write_text("".join(f"{digest(p)}  {p}\n" for p in sorted(files+[out])))
