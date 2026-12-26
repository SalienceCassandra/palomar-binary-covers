"""Independent exact and numerical cross-checks of the collected paper. No original solver imports."""
import itertools as it, math,json, pathlib
import numpy as np
import sympy as s
from collections import Counter
import csv
out={}
def det_batch(a):
    n=a.shape[-1]; ans=np.zeros(a.shape[0],dtype=np.int64)
    for p in it.permutations(range(n)):
        sign=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        ans+=sign*np.prod(a[:,np.arange(n),p],axis=1)
    return ans
def mask_matrix(d):
    bits=np.arange(1<<((d-1)**2),dtype=np.int64)
    m=np.ones((len(bits),d,d),dtype=np.int64)
    m[:,1:,1:]=(1-2*((bits[:,None]>>np.arange((d-1)**2))&1)).reshape(-1,d-1,d-1)
    return m
out['sign_class_principal_minors']={}
for d in [3,4,5]:
    B=mask_matrix(d); G=B@B.transpose(0,2,1); D=4*(d-1)*np.eye(d,dtype=np.int64)-G
    good=np.ones(len(B),dtype=bool)
    for k in range(1,d+1):
        for I in it.combinations(range(d),k):
            good &= det_batch(D[:,I,:][:,:,I])>=0
    out['sign_class_principal_minors'][d]=[len(B),int(good.sum()),int((~good).sum())]
    with pathlib.Path(__file__).with_name(f'K{d}{d}_masks.csv').open() as stream:
        records=list(csv.DictReader(stream))
        assert len(records)==len(good)
        for k,row in enumerate(records):
            assert int(row['normalized_mask'])==k
            assert (row['status']!='reject')==bool(good[k])
    if d==4:
        B4=B;good4=good
bad=list(map(int,np.flatnonzero(~good4))); vals=np.flatnonzero(good4)
pair_count=sum(bool(good4[a^b]) for a,b in it.combinations(vals,2))
even=[i for i in range(1,512) if not i.bit_count()%2]
norms=[float(np.linalg.norm(B4[i],ord=2)) for i in [3,5,14,6,13,11,8]]
x=s.Symbol('x')
polys=Counter(str(s.factor(s.Matrix((B4[i]@B4[i].T).tolist()).charpoly(x).as_expr())) for i in even)
out['K44']={'bad_masks':bad,'pairs':math.comb(len(vals),2),'compatible':pair_count,'two_spaces':pair_count//3,'even_count':len(even),'max_even_norm':max(float(np.linalg.norm(B4[i],ord=2)) for i in even),'witness_norms':norms,'even_character_gram_polynomial_counts':dict(polys),'odd_good_example':next(int(i) for i in vals if int(i).bit_count()%2)}
assert out['sign_class_principal_minors']=={3:[16,15,1],4:[512,495,17],5:[65536,63610,1926]}
assert bad==[0,1,2,4,7,8,16,32,56,64,73,128,146,256,292,448,511]
assert pair_count==118425 and all(good4[even])
assert polys == Counter({'x**2*(x - 12)*(x - 4)':24,'x*(x - 4)*(x**2 - 12*x + 16)':72,'x**2*(x - 8)**2':9,'x*(x - 8)*(x - 4)**2':72,'(x**2 - 8*x + 8)**2':72,'(x - 4)**4':6})
assert all(good4[i] for i in [3,5,14,6,13,11]) and not good4[8]
assert good4[11] and 11 .bit_count()%2==1
print("PASS — all principal-minor and polynomial decisions agree mask by mask, with the same even inventory")
