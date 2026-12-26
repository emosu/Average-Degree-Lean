"""Rebuild with stock dependencies on LEAN_PATH. No local oleans are reused."""
from pathlib import Path
import os, re, shutil, subprocess, tempfile

root = Path(__file__).resolve().parent
env = os.environ.copy()
entries = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
sources = {p.stem:p for p in (root/"V6").glob("*.lean")}
with tempfile.TemporaryDirectory(prefix="v6-") as folder:
    d=Path(folder)
    (d/"V6").mkdir()
    shutil.copyfile(root/"lean-toolchain",d/"lean-toolchain")
    version=subprocess.check_output(["lean","--version"],cwd=d,env=env,text=True)
    if "version 4.19.0," not in version:
        raise RuntimeError("Expected Lean 4.19.0. Found "+version)
    print(version,flush=True)
    env["LEAN_PATH"]=os.pathsep.join([folder]+entries)
    for p in list(sources.values())+[root/n for n in ("V6.lean","Audit.lean","Statements.lean")]:
        shutil.copyfile(p,d/p.relative_to(root))
    def run(*args):
        subprocess.run(["lean",*args],cwd=d,env=env,check=True)
    seen=set()
    def build(p):
        if p in seen:
            return
        for dep in re.findall(r"(?m)^import V6\.(\w+)",(d/p).read_text(encoding="utf-8-sig")):
            build("V6/"+dep+".lean")
        print("Building",p,flush=True)
        run("-o",p[:-5]+".olean",p)
        seen.add(p)
    build("V6.lean")
    if len(seen)!=1+len(sources):
        raise RuntimeError("An expected module was not imported.")
    run("Audit.lean")
    run("Statements.lean")

