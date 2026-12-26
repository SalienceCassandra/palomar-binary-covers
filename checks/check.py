"""Exhaustive integer certificate for normalized signings and binary subspaces."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import csv
import json

OUT = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O to enable mathematical assertions.")


def mask_rows(d,m):
    """Negative signs in each row, first column represented by bit zero."""
    return (0,) + tuple(((m >> (j*(d-1))) & ((1 << (d-1))-1)) << 1 for j in range(d-1))


def normalize(rows):
    d = len(rows)
    result = 0
    for i,x in enumerate(rows[1:]):
        y = x ^ rows[0]
        if y & 1:
            y ^= (1 << d)-1
        result |= (y >> 1) << (i*(d-1))
    return result


def gram(rows):
    d = len(rows)
    return tuple(tuple(d - 2*(x ^ y).bit_count() for y in rows) for x in rows)


def charpoly(A):
    """det(tI-A) by signed-permutation expansion, descending coefficients."""
    n = len(A)
    partial = {0:[1]}
    for i,row in enumerate(A):
        new = {}
        for used, cs in partial.items():
            for j, x in enumerate(row):
                if used >> j & 1 or (i != j and x == 0):
                    continue
                sign = (-1)**((used >> (1+j)).bit_count())
                dst = new.setdefault(used | (1 << j), [0]*(i+2))
                for k,c in enumerate(cs):
                    dst[k] -= sign*c*x
                    if i == j:
                        dst[k+1] += sign*c
        partial = new
    return tuple(reversed(partial[(1<<n)-1]))


def translate(q,a):
    """p(t+a), with descending coefficient convention."""
    n = len(q)-1
    return tuple(sum(q[n-i]*comb(i,j)*a**(i-j) for i in range(j,n+1))
                 for j in range(n,-1,-1))


@cache
def data(rows):
    """Row order does not affect Gram spectrum, switching minimum or inertia."""
    d = len(rows)
    poly = charpoly(gram(rows))
    shifted = translate(poly, 4*(d-1))
    status = "reject" if min(shifted) < 0 else ("boundary" if shifted[-1]==0 else "strict")
    # Enumerate column signings up to global sign. Each row can subsequently
    # take its lower of the two complementary support weights.
    minimum = min(sum(min(w,d-w) for w in ((x ^ col).bit_count() for x in rows))
                  for col in range(0,1<<d,2))
    return poly, shifted, status, minimum


def exact_status(d,m):
    return data(tuple(sorted(mask_rows(d,m))))


def signs(d):
    total = 1 << ((d-1)**2)
    status_counts = Counter()
    support_counts = Counter()
    spectral = Counter()
    bad = []
    even = Counter()
    with (OUT/f'K{d}{d}_masks.csv').open('w', encoding='utf-8',newline='') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(['normalized_mask','minimum_negatives','status','gram_polynomial','shifted_polynomial'])
        for m in range(total):
            rows = mask_rows(d,m)
            assert normalize(rows)==m
            q, shifted, status, minimum = exact_status(d,m)
            status_counts[status] += 1
            support_counts[minimum,status] += 1
            spectral[q] += 1
            if status == 'reject':
                bad.append(m)
            if d == 4:
                G = gram(rows)
                vec = tuple(1 if v[0]>=0 else -1 for v in G)
                if status == 'reject':
                    assert sum(G[i][j]*vec[i]*vec[j] for i,j in product(range(4),repeat=2)) > 48
                else:
                    assert all(sum(map(abs,r))<=12 for r in G)
                if m and m.bit_count()%2 == 0:
                    even[q] += 1
            w.writerow([m,minimum,status,' '.join(map(str,q)),' '.join(map(str,shifted))])
    assert (total,total-len(bad),len(bad)) == {3:(16,15,1),4:(512,495,17),5:(65536,63610,1926)}[d]
    if d==5:
        assert status_counts['boundary'] == 1150
    out = {'total':total,'admissible':total-len(bad),'status':dict(sorted(status_counts.items())),
           'support_by_status':[[w,s,v] for (w,s),v in sorted(support_counts.items())],
           'gram_polynomials':[[list(q),count] for q,count in sorted(spectral.items())]}
    return out,bad,even


def gf2_rank(vs):
    basis = {}
    for v in vs:
        while v:
            j=v.bit_length()-1
            if j not in basis:
                basis[j]=v
                break
            v ^= basis[j]
    return len(basis)


@cache
def gaussian(n,r):
    if r<0 or r>n:
        return 0
    if r==0:
        return 1
    return gaussian(n-1,r-1) + (1<<r)*gaussian(n-1,r)


def census(bad):
    """Inclusion-exclusion over the nonzero forbidden vectors, by span rank."""
    counts = Counter()
    for size in range(len(bad)+1):
        for subset in combinations(bad,size):
            counts[size,gf2_rank(subset)] += 1
    n=9
    by_rank = [sum((-1)**s*m*gaussian(n-j,r-j) for (s,j),m in counts.items())
               for r in range(n+1)]
    with (OUT/'K44_inclusion_exclusion.csv').open('w',encoding='utf-8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['forbidden_subset_size','binary_rank','count'])
        w.writerows((s,j,m) for (s,j),m in sorted(counts.items()))
    assert sum(counts.values())==65536
    assert by_rank[:3] == [1,495,39475] and by_rank[-2:]==[1,0]
    return by_rank


def quotient_census(q):
    """Count good kernels of codimension q by their RREF parity check matrix.
    
    Each of its nine columns is nonzero since coordinate vectors are forbidden.
    The other forbidden words are three row triples, three column triples, and
    the full 9-set. Maximality holds exactly when every nonzero column-space
    vector occurs as some forbidden syndrome.
    """
    seen=valid=maximal=0
    full=(1<<(1<<q))-2
    for pivots in combinations(range(9),q):
        choices=[]
        rank=0
        for j in range(9):
            if j in pivots:
                choices.append((1 << rank,))
                rank+=1
            else:
                choices.append(range(1,1 << rank))
        for a,b,c,d,e,f,g,h,i in product(*choices):
            seen+=1
            r=a^b^c
            s=d^e^f
            t=g^h^i
            u=a^d^g
            v=b^e^h
            w=c^f^i
            z=r^s^t
            if r and s and t and u and v and w and z:
                valid+=1
                mask=((1<<a)|(1<<b)|(1<<c)|(1<<d)|(1<<e)|(1<<f)|(1<<g)|(1<<h)|(1<<i)|
                      (1<<r)|(1<<s)|(1<<t)|(1<<u)|(1<<v)|(1<<w)|(1<<z))
                maximal+=(mask==full)
    return {'q':q,'nonzero_column_RREF_matrices':seen,'valid':valid,'inclusion_maximal':maximal}


def classify4(bad,even):
    singles = []
    for i,j in product(range(4),repeat=2):
        block = [0]*4
        block[i] = 1<<j
        singles.append(normalize(tuple(block)))
    assert sorted(singles)==bad[1:] and bad[0]==0
    assert all(x.bit_count()%2==1 for x in bad[1:])
    admissible_hyperplanes=[h for h in range(1,512)
                            if all((h&x).bit_count()%2 for x in bad[1:])]
    assert admissible_hyperplanes==[511]
    good=sorted(set(range(512))-set(bad))
    compatible=sum((x^y) not in bad for x,y in combinations(good,2))
    assert compatible==118425 and 11 in good
    assert gf2_rank([3,5,14])==3
    assert all(x in good for x in [3,5,14,6,13,11]) and 3^5^14==8 and 8 in bad
    # Gram factors expanded in descending order, including zero coefficients.
    expected={(1,-16,48,0,0):24,(1,-16,64,-64,0):72,
              (1,-16,64,0,0):9,(1,-16,80,-128,0):72,
              (1,-16,80,-128,64):72,(1,-16,96,-256,256):6}
    assert even==expected,even
    assert all(min(translate(q,12))>=0 for q in even)
    assert sum(m for q,m in even.items() if translate(q,12)[-1]==0)==24
    assert all(translate(q,12)[-2]>0 for q in even if translate(q,12)[-1]==0)
    zero_mult=6+2*sum(next(j for j,v in enumerate(reversed(q)) if v)*m for q,m in even.items())
    # Cover edge-label evaluation for the concrete generator matrix [I8 | 1].
    character_masks=[x|((x.bit_count()%2)<<8) for x in range(256)]
    assert len(set(character_masks))==256 and zero_mult==426
    assert set(character_masks)=={x for x in range(512) if x.bit_count()%2==0}
    census_by_rank=census(bad[1:])
    quotients=[quotient_census(q) for q in range(1,5)]
    assert all(row['valid']==census_by_rank[9-row['q']] for row in quotients)
    maximal_by_rank=[0]*10
    for row in quotients:
        maximal_by_rank[9-row['q']]=row['inclusion_maximal']
    assert census_by_rank==[1,495,39475,630003,2042247,1204575,96403,597,1,0]
    assert maximal_by_rank==[0,0,0,0,0,0,46440,342,1,0]
    return {'rejected':bad,'single_edge_masks_row_major':singles,
            'good_hyperplane_normals':admissible_hyperplanes,
            'ordered_by_dimension_0_to_9':census_by_rank,
            'inclusion_maximal_by_dimension_0_to_9':maximal_by_rank,
            'RREF_independent_check':quotients,'good_pairs':comb(len(good),2),
            'compatible_pairs':compatible,'good_planes':compatible//3,
            'witness_masks':[3,5,14,6,13,11,8],
            'new_gram_inventory':[[list(q),m] for q,m in sorted(even.items())],
            'trivial_gram_polynomial':[1,-16,0,0,0],
            'sheets':len(character_masks),'vertices':8*len(character_masks),
            'zero_multiplicity':zero_mult,'boundary_multiplicity_each_sign':24}


if __name__ == '__main__':
    result={}
    for d in (3,4,5):
        stats,bad,even=signs(d)
        result[f'K{d}{d}']=stats
        if d==4:
            stats.update(classify4(bad,even))
        print(d,stats['total'],stats['status'],stats['support_by_status'],flush=True)
    print('Admissible subspaces (rank 0 through 9):',result['K44']['ordered_by_dimension_0_to_9'])
    print('Maximal by inclusion (rank 0 through 9):',result['K44']['inclusion_maximal_by_dimension_0_to_9'])
    print('New Gram factors:',result['K44']['new_gram_inventory'])
    print('PASS — normalized masks, parity space, exact spectrum and binary subspace census')
    (OUT/'summary.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
