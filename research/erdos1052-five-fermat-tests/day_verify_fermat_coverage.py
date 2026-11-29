"""Independently check FermatSearch's completed trial-factor ranges against a 69-bit cap."""
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
import json
import sys

class Table(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows=[]
        self.row=None
        self.cell=None
    def handle_starttag(self,tag,attrs):
        if tag=='tr':self.row=[]
        if tag=='td' and self.row is not None:self.cell=[]
    def handle_data(self,text):
        if self.cell is not None:self.cell.append(text)
    def handle_endtag(self,tag):
        if tag=='td' and self.row is not None and self.cell is not None:
            self.row.append(''.join(self.cell).strip())
            self.cell=None
        if tag=='tr' and self.row is not None:
            self.rows.append(self.row)
            self.row=None
            self.cell=None

def table(path):
    parser=Table()
    parser.feed(Path(path).read_text(encoding='utf8',errors='replace'))
    parser.close()
    return parser.rows

def number(s):return int(s.replace(',',''))

def verify(done,catalog):
    levels=(20,24,33,34,35)
    cap=2**69
    completed=[]
    for row in table(done):
        if len(row)!=8 or row[6].casefold()!='factoring':continue
        who,n0,n1,k0,k1,_,_,date=row
        completed.append((number(n0),number(n1),number(k0),number(k1),who,date))
    assert len(completed)>1000
    factor_rows=[r for r in table(catalog) if len(r)>=7 and r[0].strip().isdigit()]
    assert any(r[0]=='21' and number(r[3])==4485296422913 for r in factor_rows)
    listed=Counter(int(r[0]) for r in factor_rows)
    assert all(listed[t]==0 for t in levels)
    selected=set()
    endpoint_count=0
    for t in levels:
        for n in range(t+2,69):
            top=(cap-1)//2**n
            if top%2==0:top-=1
            assert top>=1
            assert pow(2,1<<t,(1<<n)+1)!=(1<<n)
            endpoint_count+=1
            point=3
            while point<=top:
                choices=[r for r in completed if r[0]<=n<=r[1] and r[2]<=point<=r[3]]
                if not choices:raise ValueError(f'Uncovered k={point}, n={n}, F_{t}')
                best=max(choices,key=lambda r:(r[3],r[1]-r[0]))
                selected.add(best)
                point=(best[3]//2)*2+1+(2 if best[3]%2 else 0)
    return dict(levels=levels,cap=cap,exact_k_one_checks=endpoint_count,
                completed_trial_records=len(completed),catalog_factor_rows=len(factor_rows),
                selected_records=sorted(selected))

if __name__=='__main__':
    result=verify(*sys.argv[1:3])
    print(json.dumps(result,indent=2))
