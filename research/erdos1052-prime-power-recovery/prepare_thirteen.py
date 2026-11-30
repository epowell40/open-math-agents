"""Build the exact merged classification through exponent 13, credited to
@ChristFollower873461, and its five pinned project dependencies."""
import argparse
from hashlib import sha1
import os
from pathlib import Path
import subprocess

PREFIX="Erdos1052.erdos_1052.R2"
SOURCES=[
    ("","c5f40fc45e3bbb0fe864d5dab587d9088818cec6"),
    (".H1.R1","cca04f5f96b85d84576a88316d7d7cc5a2caeece"),
    (".H1.R1.H1.R2","8622b9bd7c1cd338c8c3658147a341002127f6bf"),
    (".H1.R1.H1.R2.H2.R1","cee84e54167c43bbc4b99fb3c144f6f7c907eaf2"),
    (".H1.R1.H1.R2.H2.R1.H2.R3","2c3043a932c5df56a3086af8023da430b261ced4"),
    (".H1.R1.H1.R2.H2.R1.H2.R3.H1","97dea41d51c102531392067164ee5a53c1abf554"),
]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project",type=Path,required=True,help="Left to Solve revision 87114239b2c3612d15a2d62a0e82ecb70e725756")
    p.add_argument("--work",type=Path,required=True,help="Empty build directory")
    a=p.parse_args()
    out=a.work.resolve()
    if out.exists() and any(out.iterdir()):p.error("Choose an empty build directory")
    if "4.33.1" not in subprocess.check_output(["lean","--version"],text=True):p.error("Use the pinned Lean 4.33.1")
    paths=[str(Path(v).resolve()) for v in os.environ.get("LEAN_PATH","").split(os.pathsep) if v]
    env={**os.environ,"LEAN_PATH":os.pathsep.join([str(out),*paths])}
    (out/"OMAReductions").mkdir(parents=True)
    (out/"logs").mkdir()
    for i,(suffix,expected) in enumerate(SOURCES):
        name=PREFIX+suffix
        final=i==len(SOURCES)-1
        source=a.project/("proofs" if final else "reductions")/(name+".lean")
        data=source.read_bytes().replace(b"\r\n",b"\n")
        assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==expected,source
        relative=Path("OfficialThirteen.lean") if final else Path("OMAReductions")/("R_"+name.replace(".","_")+".lean")
        (out/relative).write_bytes(data)
        with (out/"logs"/(relative.stem+".log")).open("w") as log:
            subprocess.run(["lean","-j","1","-o",str(relative.with_suffix(".olean")),str(relative)],check=True,cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT)
        print("Checked",name,flush=True)
    print("Verified all six original sources.",flush=True)
if __name__=="__main__":
    main()
