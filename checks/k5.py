"""Switching-support geometry and permutation/transpose orbits of K5,5."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import csv
import json
from check import normalize, mask_rows, exact_status

OUT = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O to enable mathematical assertions.")


def step(m):
    """Adjacent row/column swaps and transposition, then switch-normalize."""
    rows=mask_rows(5,m)
    for j in range(4):
        r=list(rows)
        r[j],r[j+1]=r[j+1],r[j]
        yield normalize(r)
        diff=tuple(((x>>j)^(x>>(j+1)))&1 for x in rows)
        yield normalize(tuple(x^(f*(3<<j)) for x,f in zip(rows,diff)))
    yield normalize([sum(((x>>j)&1)<<i for i,x in enumerate(rows)) for j in range(5)])


def orbit(m):
    seen={m}
    todo=[m]
    while todo:
        for y in step(todo.pop()):
            if y not in seen:
                todo.append(y)
                seen.add(y)
    return seen


def minimizers(m):
    """All supports of minimum cardinality in a single switching class.
    With odd row length, each fixed column flip has a unique optimal row flip.
    """
    rows=mask_rows(5,m)
    best=26
    choices=[]
    for c in range(0,32,2):
        r=tuple(min((x^c,x^c^31),key=int.bit_count) for x in rows)
        w=sum(x.bit_count() for x in r)
        if w<best:
            choices=[]
            best=w
        if w==best:
            choices.append(r)
    assert len(set(choices))==len(choices)
    return best,choices


def shape(rows):
    """Describe the edge-support components by number of edges and side."""
    edges={i:set() for i in range(10)}
    for i,r in enumerate(rows):
        for j in range(5):
            if r>>j&1:
                edges[i].add(5+j)
                edges[5+j].add(i)
    assert max(map(len,edges.values()))<=2
    remaining={i for i in edges if edges[i]}
    parts=[]
    while remaining:
        comp={remaining.pop()}
        todo=list(comp)
        while todo:
            new=edges[todo.pop()] & remaining
            remaining-=new
            todo.extend(new)
            comp|=new
        n=sum(len(edges[x]) for x in comp)//2
        if len(comp)==n:
            part=f'C{n}'
        else:
            assert len(comp)==n+1
            side='' if n%2 else ('L' if sum(v<5 for v in comp)*2>len(comp) else 'R')
            part=f'P{n}'+side
        parts.append(part)
    if not parts:
        return "empty"
    swap = str.maketrans('LR','RL')
    return min('+'.join(sorted(parts)), '+'.join(sorted(x.translate(swap) for x in parts)))


def support_certificate(m):
    w, supports=minimizers(m)
    types=Counter()
    for r in supports:
        assert normalize(r)==m
        types[shape(r)]+=1
    q,shifted,status,minimum=exact_status(5,m)
    assert w==minimum
    return w,types,q,shifted,status


def audit():
    by_mask={}
    orbits=[]
    matching=set()
    for rs in combinations(range(5),3):
        for cs in permutations(range(5),3):
            rows=[0]*5
            for i,j in zip(rs,cs):
                rows[i]=1<<j
            matching.add(normalize(rows))
    assert len(matching)==600
    counts=Counter()
    for m in range(65536):
        if m in by_mask:
            continue
        members=orbit(m)
        assert min(members)==m and members.isdisjoint(by_mask)
        w,types,q,s,status=support_certificate(m)
        # Independently verify the spectrum, minimum weight and all minimum
        # support types of every switching class in the orbit.
        for u in members:
            by_mask[u]=m
            assert support_certificate(u)==(w,types,q,s,status)
            assert (u in matching)==(w==3 and status=='boundary')
            assert (status=='reject')==(w<3 or (w==3 and u not in matching))
            assert (status=='boundary')==(u in matching or
                    (w==4 and bool(set(types) & {'C4','P2L+P2R'})))
        counts[w,status]+=len(members)
        orbits.append(dict(representative=m,classes=len(members),minimum_negatives=w,
                           minimum_supports=sum(types.values()),
                           support_shapes=json.dumps(dict(sorted(types.items())),separators=(',',':')),
                           status=status,gram_polynomial=' '.join(map(str,q)),
                           shifted_polynomial=' '.join(map(str,s))))
        print(m,len(members),w,dict(types),status,s,flush=True)
    assert len(by_mask)==65536 and len(orbits)==30
    assert counts[3,'boundary']==600 and counts[4,'boundary']==550
    assert sum(t for (w,s),t in counts.items() if s=='boundary')==1150
    with (OUT/'K55_orbits.csv').open('w',encoding='utf-8',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(orbits[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(orbits)
    with (OUT/'K55_orbit_members.csv').open('w',encoding='utf-8',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['mask','orbit_representative','three_edge_matching'])
        writer.writerows((u,by_mask[u],int(u in matching)) for u in range(65536))
    print('PASS —',len(orbits),'orbits, 1150 boundary signings, 600 three-edge matchings')


if __name__=='__main__':
    audit()
