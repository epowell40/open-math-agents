"""Replay the checked research proof in the project's pinned Lean environment."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
allowed = {"propext", "Classical.choice", "Quot.sound"}
with tempfile.TemporaryDirectory(prefix="left-to-solve-") as tmp:
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([tmp, *paths])
    checked = set()

    def check(name):
        if name in checked:
            return
        source = root / (name + ".lean")
        code = source.read_text(encoding="utf8")
        for dep in re.findall(r"^import (\w+)$", code, re.M):
            if (root / (dep + ".lean")).is_file():
                check(dep)
        shutil.copyfile(source, Path(tmp) / source.name)
        run = subprocess.run(["lean", "-j", "1", "-o", name+".olean", source.name],
                             env=env, cwd=tmp, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        output = " ".join(run.stdout.split())
        if run.returncode or "sorryAx" in output:
            raise SystemExit(run.stdout)
        for theorem in re.findall(r"^#print axioms (\S+)\s*$", code, re.M):
            deps = re.search(re.escape("'"+theorem+"' depends on axioms: [")+r"([^\]]*)\]", output)
            if (deps and set(deps[1].split(", ")) <= allowed) or "'"+theorem+"' does not depend on any axioms" in output:
                continue
            raise SystemExit(f"Unexpected proof-checker report for {theorem}: {run.stdout}")
        checked.add(name)
        print("Checked", name, flush=True)

    check("DayWidePowerTable")
    check("DaySevenTerminalBounds")
    check("DayFermatCompanion")
    check("DayBinarySquarefree")
