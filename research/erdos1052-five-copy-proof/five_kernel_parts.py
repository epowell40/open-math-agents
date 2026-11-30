"""Partition the five-copy search into deterministic Lean modules."""
import five_search_inputs as search

def partition(state,path,parts,limit):
    children,offer,rows=search.descend(state)
    nodes=1
    work=len(rows)+10+25*bool(offer)
    refs=[]
    for child in children:
        n,w,ds=partition(child,path+(child[0],),parts,limit)
        nodes+=n
        work+=w
        refs.extend(ds)
    if work<limit and path:
        return nodes,work,refs
    index=len(parts)
    parts.append(dict(id=index,path=path,state=state,nodes=nodes,work=work,requires=refs))
    return 0,0,[index]

def lean_list(values):
    return '['+','.join(map(str,values))+']'

def state_literal(s):
    x,free,b,n,d=s
    return f'⟨{x},{lean_list(free)},{b},{n},{d}⟩'

