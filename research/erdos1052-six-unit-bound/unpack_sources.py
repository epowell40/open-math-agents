"""Inspect or unpack the original checked Lean sources without running them."""
import argparse
import base64
import hashlib
import io
import lzma
from pathlib import Path
import re
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
group = parser.add_mutually_exclusive_group(required=True)
group.add_argument("--list", action="store_true")
group.add_argument("--show", metavar="FILENAME")
group.add_argument("--out", type=Path, metavar="DIRECTORY")
args = parser.parse_args()
root = Path(__file__).resolve().parent
parts = ['SourcePart001.py', 'SourcePart002.py', 'SourcePart003.py', 'SourcePart004.py', 'SourcePart005.py', 'SourcePart006.py', 'SourcePart007.py', 'SourcePart008.py', 'SourcePart009.py', 'SourcePart010.py', 'SourcePart011.py', 'SourcePart012.py', 'SourcePart013.py', 'SourcePart014.py', 'SourcePart015.py', 'SourcePart016.py', 'SourcePart017.py', 'SourcePart018.py', 'SourcePart019.py', 'SourcePart020.py', 'SourcePart021.py', 'SourcePart022.py', 'SourcePart023.py', 'SourcePart024.py', 'SourcePart025.py', 'SourcePart026.py', 'SourcePart027.py', 'SourcePart028.py', 'SourcePart029.py', 'SourcePart030.py', 'SourcePart031.py', 'SourcePart032.py', 'SourcePart033.py', 'SourcePart034.py', 'SourcePart035.py', 'SourcePart036.py', 'SourcePart037.py', 'SourcePart038.py', 'SourcePart039.py', 'SourcePart040.py', 'SourcePart041.py', 'SourcePart042.py', 'SourcePart043.py', 'SourcePart044.py', 'SourcePart045.py', 'SourcePart046.py', 'SourcePart047.py', 'SourcePart048.py', 'SourcePart049.py', 'SourcePart050.py', 'SourcePart051.py', 'SourcePart052.py', 'SourcePart053.py', 'SourcePart054.py', 'SourcePart055.py', 'SourcePart056.py', 'SourcePart057.py', 'SourcePart058.py', 'SourcePart059.py', 'SourcePart060.py', 'SourcePart061.py', 'SourcePart062.py', 'SourcePart063.py', 'SourcePart064.py', 'SourcePart065.py', 'SourcePart066.py', 'SourcePart067.py', 'SourcePart068.py', 'SourcePart069.py', 'SourcePart070.py', 'SourcePart071.py', 'SourcePart072.py', 'SourcePart073.py', 'SourcePart074.py', 'SourcePart075.py', 'SourcePart076.py', 'SourcePart077.py', 'SourcePart078.py']
compressed = bytearray()
for name in parts:
    lines = (root / name).read_text(encoding="ascii").splitlines()[1:]
    if not all(line.startswith("# ") for line in lines):
        raise ValueError("Invalid source archive part " + name)
    compressed.extend(base64.b85decode("".join(line[2:] for line in lines)))
if hashlib.sha256(compressed).hexdigest() != "f829adef3c3e037bc1b8623f32dd553d5aef686cdcd45bda65db9a139e4da498":
    raise ValueError("Source archive hash mismatch")
with tarfile.open(fileobj=io.BytesIO(lzma.decompress(compressed)), mode="r:") as archive:
    entries = archive.getmembers()
    if len(entries) != 1778 or len({e.name for e in entries}) != 1778:
        raise ValueError("Source archive directory mismatch")
    if not all(e.isfile() and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.(lean|py)", e.name) for e in entries):
        raise ValueError("Invalid source entry")
    if args.list:
        for e in entries:
            print(e.name, e.size)
    elif args.show:
        import sys
        sys.stdout.buffer.write(archive.extractfile(args.show).read())
    else:
        args.out.mkdir(exist_ok=True, parents=True)
        for e in entries:
            dest = args.out / e.name
            data = archive.extractfile(e).read()
            if dest.exists():
                if dest.read_bytes() != data:
                    raise ValueError("A different file already exists at " + str(dest))
            else:
                with dest.open("xb") as target:
                    target.write(data)
        print("Verified and unpacked", len(entries), "files to", args.out)
