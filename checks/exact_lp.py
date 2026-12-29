"""Cross-check the sharp construction by LP and certify the final equalities over Q.
For each fixed subset, optimize the separation of two jointly feasible targets.
HiGHS proposes primal/dual vectors. Only exact rational certificates are accepted.
"""
if not __debug__:
    raise SystemExit("Enable Python assertions for certificate checking.")

from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def sparse(row):
    return [(int(i),int(row[i])) for i in np.flatnonzero(row)]

def dot(row, x):
    return sum((c*x[i] for i,c in row), Q(0))

def rational(xs):
    return [Q(float(x)).limit_denominator(10**6) for x in xs]

def instance(k, gains):
    # Heap positions 1,...,2N-1 are the observed coordinates. Zero is the target.
    N = 2**k
    M = 2*N - 1
    eye = np.eye(2*N, dtype=np.int64)
    A = [eye[0], -eye[0]]
    b = [N,N]
    for leaf in range(N,2*N):
        residual = eye[leaf]-eye[0]
        width = 0*eye[0]
        child = leaf
        for g in gains:
            node = child//2
            width += (-1 if child%2 else 1)*eye[node]
            residual -= g*eye[node]
            child = node
        A.extend([residual-width,-residual-width])
        b.extend([1,1])
    A = np.kron(np.eye(2,dtype=int), np.array(A))
    b = b*2
    dif = np.concatenate((eye,-eye),axis=1)
    c = -dif[0]
    sa = [sparse(row) for row in A]
    sd = [sparse(row) for row in dif]

    def radius(indices):
        ans = linprog(c,A_ub=A,b_ub=b,A_eq=dif[list(indices)],b_eq=np.zeros(len(indices)),
                      bounds=(None,None),method='highs')
        assert ans.success, ans.message
        x = rational(ans.x)
        dual = rational(ans.ineqlin.marginals)
        price = rational(ans.eqlin.marginals)
        assert all(dot(row,x)<=v for row,v in zip(sa,b))
        assert all(dot(sd[i],x)==0 for i in indices)
        assert all(y<=0 for y in dual)
        lhs=[Q(0)]*len(c)
        for row,y in zip(sa+[sd[i] for i in indices],dual+price):
            if y:
                for j,a in row:
                    lhs[j]+=a*y
        assert lhs==list(c)
        opt = -dot(sd[0],x)
        assert opt==sum(v*y for v,y in zip(b,dual))
        return -opt/2
    return tuple(range(1,M+1)),radius

def main():
    count=0
    for k in range(1,4):
        N=2**k
        for name,g in [('constant',[N]*k),('mass',[N*2**(j+1) for j in range(k)]),
                       ('irregular',[N+2*j+1 for j in range(k)])]:
            ids,rad=instance(k,g)
            equal=Counter(rad(p) for p in combinations(ids,k+1))
            lost=[rad(tuple(j for j in ids if j!=i)) for i in ids]
            full=rad(ids)
            assert set(equal)=={Q(N)}
            assert min(lost)==Q(N,N-1) and set(lost[N-1:])=={Q(N,N-1)}
            assert full==1
            count+=sum(equal.values())+len(lost)+1
            print(f'h={k+1} {name:9s}  fixed={N} ({sum(equal.values())} subsets)'
                  f'  deletion range=[{min(lost)},{max(lost)}]  all={full}')
    print(f'{count} exact primal and dual certificates passed.')
    # The unshifted two-signal example has an estimator ignoring the selector.
    ids,rad=instance(1,[0])
    assert rad((2,3))==1
    print('Negative control passed. Without the shift both terminal readings cost radius 1.')
if __name__=='__main__':
    main()
