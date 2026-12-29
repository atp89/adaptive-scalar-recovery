"""Local consistency checks. No request is sent to any external service."""
import json, re, sys, tomllib
from pathlib import Path
import yaml

if not __debug__:
    sys.exit("Enable Python assertions.")
root = Path(__file__).resolve().parents[1]
def read(name):
    return (root/name).read_text(encoding="utf-8")
def unique(pairs):
    out={}
    for k,v in pairs:
        assert k not in out and k!='<<', k
        out[k]=v
    return out
class Strict(yaml.SafeLoader):
    pass
Strict.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,
                       lambda loader,node:unique(loader.construct_pairs(node,deep=True)))
meta=yaml.load(read("formalization.yaml"),Loader=Strict)
cfg=json.loads(read("comparator.json"),object_pairs_hook=unique)
assert meta["version"]=="v0.4"
p=meta["project"]
assert 0<len(p["name"])<=300 and 0<len(p["description"])<=10000
assert p["license"]=="Apache-2.0" and "Apache License" in read("LICENSE")
for k in ["authors","responsible_maintainers"]:
    assert p[k] and all(isinstance(s,str) and s.strip() for s in p[k])
assert meta["review"]["status"] and meta["automation"]["methods"]
assert all(m["method"] for m in meta["automation"]["methods"])
assert set(meta["classification"]["arxiv"])=={"math.NA","math.OC"}
assert any(s["relationship"]=="formalizes" for s in meta["sources"])
assert all(s["title"] and s["relationship"] in {"formalizes","adapts","background"} and
           s["type"] in {"paper","other"} for s in meta["sources"])
assert len(read("formalization.yaml").encode())<=256*1024
assert set(cfg)=={"theorem_names","permitted_axioms","challenge_module","solution_module"}
assert cfg["challenge_module"]=="Challenge" and cfg["solution_module"]=="Solution"
allowed={"Classical.choice","Quot.sound","propext"}
assert set(cfg["permitted_axioms"])==allowed
names=cfg["theorem_names"]
assert len(names)==len(set(names))==7
assert names==[s["lean"] for s in meta["alignment"]["statements"]]
assert [s[14:] for s in read("checks/Axioms.lean").splitlines() if s.startswith("#print axioms ")]==names
ch=read("Challenge.lean")
sol=read("Solution.lean")
assert len(ch.splitlines())<=1000 and len(ch.encode())<=100*1024
assert ch.count("  sorry")==len(names)
assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|implemented_by)\b",sol)
assert ch.split("variable {P :")[0]==sol.split("variable {P :")[0]
for f in root.rglob("*.lean"):
    if set(f.relative_to(root).parts)&{".lake",".venv",".git"}:
        continue
    text=f.read_text()
    assert not f.is_symlink() and text.startswith("module\n") and len(text.splitlines())<=10000
for f in [ch,sol]:
    assert all(l.startswith("public import Mathlib.") for l in f.splitlines() if re.search(r"\bimport ",l))
for name in names:
    key="theorem "+name.split(".")[-1]+" "
    assert ch.count(key)==sol.count(key)==1
    assert ch.split(key)[1].split(" := by\n")[0]==sol.split(key)[1].split(" := by\n")[0]
    line=next(l for l in read("verification/axioms.txt").splitlines() if "'"+name+"'" in l)
    assert set(line.split("[")[1][:-1].split(", "))==allowed
log=read("verification/comparator.txt")
assert log.count("kernel accepts the solution")==6 and "Your solution is okay!" in log
assert "4293 exact" in read("verification/linear-programs.txt")
manifest=json.loads(read("lake-manifest.json"))
lake=tomllib.loads(read("lakefile.toml"))
assert lake["name"]==manifest["name"]
assert read("lean-toolchain").strip()=="leanprover/lean4:v4.36.0"
assert len(manifest["packages"])==9
for pkg in manifest["packages"]:
    assert pkg["type"]=="git" and re.fullmatch(r"https://github.com/[\w.-]+/[\w.-]+",pkg["url"])
    assert re.fullmatch("[a-f0-9]{40}",pkg["rev"]) and pkg["rev"] in read("verification/dependencies.txt")
    if pkg["name"]=="mathlib":
        assert pkg["rev"]==lake["require"][0]["rev"] and pkg["url"]==lake["require"][0]["git"]
assert (root/"paper/Scalar_Recovery.pdf").read_bytes().startswith(b"%PDF")
print("Local structural checks passed. Seven matching signatures, nine pins, allowed axioms, metadata and evidence.")
print("This is an inventory check. Run the compiler and Comparator independently.")
