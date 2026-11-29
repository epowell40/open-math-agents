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
parts = ['SourcePart001.py', 'SourcePart002.py', 'SourcePart003.py', 'SourcePart004.py', 'SourcePart005.py', 'SourcePart006.py', 'SourcePart007.py', 'SourcePart008.py', 'SourcePart009.py', 'SourcePart010.py', 'SourcePart011.py', 'SourcePart012.py', 'SourcePart013.py', 'SourcePart014.py', 'SourcePart015.py', 'SourcePart016.py', 'SourcePart017.py', 'SourcePart018.py', 'SourcePart019.py', 'SourcePart020.py', 'SourcePart021.py', 'SourcePart022.py', 'SourcePart023.py', 'SourcePart024.py', 'SourcePart025.py', 'SourcePart026.py', 'SourcePart027.py', 'SourcePart028.py', 'SourcePart029.py', 'SourcePart030.py', 'SourcePart031.py', 'SourcePart032.py', 'SourcePart033.py', 'SourcePart034.py', 'SourcePart035.py', 'SourcePart036.py', 'SourcePart037.py', 'SourcePart038.py', 'SourcePart039.py', 'SourcePart040.py', 'SourcePart041.py', 'SourcePart042.py', 'SourcePart043.py', 'SourcePart044.py', 'SourcePart045.py', 'SourcePart046.py', 'SourcePart047.py', 'SourcePart048.py', 'SourcePart049.py', 'SourcePart050.py', 'SourcePart051.py', 'SourcePart052.py', 'SourcePart053.py', 'SourcePart054.py', 'SourcePart055.py', 'SourcePart056.py', 'SourcePart057.py', 'SourcePart058.py', 'SourcePart059.py', 'SourcePart060.py', 'SourcePart061.py', 'SourcePart062.py', 'SourcePart063.py', 'SourcePart064.py', 'SourcePart065.py', 'SourcePart066.py', 'SourcePart067.py', 'SourcePart068.py', 'SourcePart069.py', 'SourcePart070.py', 'SourcePart071.py', 'SourcePart072.py', 'SourcePart073.py', 'SourcePart074.py', 'SourcePart075.py', 'SourcePart076.py', 'SourcePart077.py', 'SourcePart078.py', 'SourcePart079.py', 'SourcePart080.py', 'SourcePart081.py', 'SourcePart082.py', 'SourcePart083.py', 'SourcePart084.py', 'SourcePart085.py', 'SourcePart086.py', 'SourcePart087.py', 'SourcePart088.py', 'SourcePart089.py', 'SourcePart090.py', 'SourcePart091.py', 'SourcePart092.py', 'SourcePart093.py', 'SourcePart094.py', 'SourcePart095.py', 'SourcePart096.py', 'SourcePart097.py', 'SourcePart098.py', 'SourcePart099.py', 'SourcePart100.py', 'SourcePart101.py', 'SourcePart102.py', 'SourcePart103.py', 'SourcePart104.py', 'SourcePart105.py', 'SourcePart106.py', 'SourcePart107.py', 'SourcePart108.py', 'SourcePart109.py', 'SourcePart110.py', 'SourcePart111.py', 'SourcePart112.py', 'SourcePart113.py', 'SourcePart114.py', 'SourcePart115.py', 'SourcePart116.py', 'SourcePart117.py', 'SourcePart118.py', 'SourcePart119.py', 'SourcePart120.py', 'SourcePart121.py', 'SourcePart122.py', 'SourcePart123.py', 'SourcePart124.py', 'SourcePart125.py', 'SourcePart126.py', 'SourcePart127.py', 'SourcePart128.py', 'SourcePart129.py', 'SourcePart130.py', 'SourcePart131.py', 'SourcePart132.py', 'SourcePart133.py', 'SourcePart134.py', 'SourcePart135.py', 'SourcePart136.py', 'SourcePart137.py', 'SourcePart138.py', 'SourcePart139.py', 'SourcePart140.py', 'SourcePart141.py', 'SourcePart142.py', 'SourcePart143.py', 'SourcePart144.py', 'SourcePart145.py', 'SourcePart146.py', 'SourcePart147.py', 'SourcePart148.py', 'SourcePart149.py', 'SourcePart150.py', 'SourcePart151.py', 'SourcePart152.py', 'SourcePart153.py', 'SourcePart154.py', 'SourcePart155.py', 'SourcePart156.py', 'SourcePart157.py', 'SourcePart158.py', 'SourcePart159.py', 'SourcePart160.py', 'SourcePart161.py', 'SourcePart162.py']
compressed = bytearray()
for name in parts:
    lines = (root / name).read_text(encoding="ascii").splitlines()[1:]
    if not all(line.startswith("# ") for line in lines):
        raise ValueError("Invalid source archive part " + name)
    compressed.extend(base64.b85decode("".join(line[2:] for line in lines)))
if hashlib.sha256(compressed).hexdigest() != "8cdea8733103c38cd346f19803a47d9a415ec1f6f28c8eef7fd4527db7c04385":
    raise ValueError("Source archive hash mismatch")
with tarfile.open(fileobj=io.BytesIO(lzma.decompress(compressed)), mode="r:") as archive:
    entries = archive.getmembers()
    if len(entries) != 3225 or len({e.name for e in entries}) != 3225:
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
