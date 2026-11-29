"""Replay the four-factor bound and the odd-multiple-of-nine exclusion."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root=Path(__file__).resolve().parent
names=["DayFourCore",*[f"DayFourP{i:03}" for i in range(62)],"DayNine","DayNineFinal"]
with tempfile.TemporaryDirectory() as tmp:
    env=os.environ.copy()
    # Resolve relative entries before changing the working directory.
    search=[str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
    env["LEAN_PATH"]=os.pathsep.join([tmp,*search])
    for name in names:
        shutil.copyfile(root/(name+".lean"),Path(tmp)/(name+".lean"))
        result=subprocess.run(["lean","-j","1","-o",name+".olean",name+".lean"],cwd=tmp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if result.returncode or "sorryAx" in result.stdout:
            raise SystemExit(result.stdout)
        if name!="DayFourCore":
            theorem=(root/(name+".lean")).read_text(encoding="utf8").split("#print axioms ")[-1].strip()
            match=re.search(re.escape("'"+theorem+"' depends on axioms: [")+r"([^\]]*)\]", " ".join(result.stdout.split()))
            if not match or not set(match[1].split(", "))<={"propext","Classical.choice","Quot.sound"}:
                raise SystemExit(f"Unexpected axiom report for {theorem}: {result.stdout}")
        print("Checked",name,flush=True)
