"""Independent vectorized quotient count via all nonzero columns, no RREF.
Python 3.10+, NumPy. Uses transitivity to prescribe the first column.
"""
import numpy as np
from math import prod
for q in range(1,4):
    k=2**q-1
    n=0
    for offset in range(0,k**8,100000):
        z=np.arange(offset,min(offset+100000,k**8))
        a=[np.ones(len(z),dtype=int)]
        for _ in range(8):
            a.append(z%k+1)
            z=z//k
        s=[a[i]^a[i+1]^a[i+2] for i in (0,3,6)]
        t=[a[i]^a[i+3]^a[i+6] for i in (0,1,2)]
        seen=np.bitwise_or.reduce([1<<v for v in a+s+t+[s[0]^s[1]^s[2]]],axis=0)
        n+=int((seen==2**(k+1)-2).sum())
    g=prod(2**q-2**i for i in range(q))
    print(q, n, k, g, n*k//g)
    assert n*k==g*[0,1,342,46440][q]
print("PASS: maximal kernels in dimensions 8, 7, 6")
