#!/usr/bin/env python3
"""Computer proofs of cases of the rank conjecture of the note (arithmetic modulo 1000003).

For a random invariant form T of degree 2m on the free Lie algebra on d generators, computes the
rank of  D  |->  T(D.,.) + T(.,D.)  from maps D: V -> F_{s+1} to invariant forms of degree 2m - s,
and compares it with  min(N_{2m-s}, d w_{s+1} - w_s).  The rank cannot exceed this, and reduction
modulo a prime cannot raise it, so equality proves the case in characteristic zero.

Then it checks that for d = 3, m = 3 some nondegenerate middle forms have a smaller rank, which gives
non graded algebras of nilpotency index 5.

Run with --long for the larger cases (several minutes).
"""
import itertools, random, sys
P=1000003
def add(a,b,c=1):
    for k,v in b.items():
        a[k]=(a.get(k,0)+c*v)%P
        if not a[k]: del a[k]
    return a
def mul(a,b):
    out={}
    for k,v in a.items():
        for l,w in b.items(): out[k+l]=(out.get(k+l,0)+v*w)%P
    return out
def br(a,b): return add(mul(a,b),mul(b,a),-1)
class Ech:
    def __init__(s): s.piv={}
    def reduce(s,v):
        v=dict(v)
        for p,r in s.piv.items():
            if p in v: add(v,r,-v[p])
        return v
    def add(s,v):
        v=s.reduce(v)
        if not v: return False
        p=next(iter(v)); inv=pow(v[p],P-2,P); v={k:x*inv%P for k,x in v.items()}
        for q,r in s.piv.items():
            if p in r: add(r,v,-r[p])
        s.piv[p]=v; return True
def lyndon(d,n):
    return [w for w in itertools.product(range(d),repeat=n) if all(w<w[i:]+w[:i] for i in range(1,n))]
B={}
def basis(d,n):
    if (d,n) not in B:
        def el(w):
            if len(w)==1: return {w:1}
            for i in range(1,len(w)):
                s=w[i:]
                if all(s<s[j:]+s[:j] for j in range(1,len(s))): return br(el(w[:i]),el(s))
        B[d,n]=[el(w) for w in lyndon(d,n)]
    return B[d,n]
def necks(d,n):
    seen=set(); out=[]
    for w in itertools.product(range(d),repeat=n):
        if w not in seen:
            R={w[i:]+w[:i] for i in range(n)}; seen|=R; out.append(R)
    return out
class Forms:
    """invariant forms of degree k, as functionals phi on necklaces"""
    def __init__(s,d,k):
        s.d,s.k=d,k; s.nk=necks(d,k); s.idx={w:i for i,R in enumerate(s.nk) for w in R}
        s.vec={}
        E=Ech(); s.phis=[]
        # choose independent forms by their values on x_i x F_{k-1}
        cols={}
        for i in range(d):
            for j,b in enumerate(basis(d,k-1)):
                for w,c in b.items():
                    for key,cc in (((i,)+w,c),):
                        n=s.idx[key]; cols.setdefault(n,{}); cols[n][(i,j)]=(cols[n].get((i,j),0)+cc)%P
        for n,v in cols.items():
            v={a:b for a,b in v.items() if b}
            if E.add(v): s.phis.append(n)
        s.E=E; s.dim=len(s.phis)
    def value(s,phi,prod):  # phi: dict necklace->coef ; prod: tensor of length k
        return sum(c*phi.get(s.idx[w],0) for w,c in prod.items())%P
def der(D,t):  # derivation of the tensor algebra with D(letter i)=D[i]
    out={}
    for w,c in t.items():
        for p,l in enumerate(w):
            for u,e in D[l].items():
                k=w[:p]+u+w[p+1:]; out[k]=(out.get(k,0)+c*e)%P
    return {k:v for k,v in out.items() if v}
def rank_delta(d,m,s,T,FT):
    k=2*m-s; W=basis(d,k-1); E=Ech(); r=0
    for i in range(d):
        for a in basis(d,s+1):
            D=[a if j==i else {} for j in range(d)]
            row={}
            for x in range(d):
                for j,w in enumerate(W):
                    v=(FT.value(T,mul(D[x],w))+FT.value(T,mul({(x,):1},der(D,w))))%P
                    if v: row[(x,j)]=v
            r+=E.add(row)
    return r


def det(A):
    A=[r[:] for r in A]; res=1
    for c in range(len(A)):
        p=next((r for r in range(c,len(A)) if A[r][c]),None)
        if p is None: return 0
        if p!=c: A[c],A[p]=A[p],A[c]; res=-res
        res=res*A[c][c]%P; inv=pow(A[c][c],P-2,P)
        for r in range(c+1,len(A)):
            f=A[r][c]*inv%P
            A[r]=[(x-f*y)%P for x,y in zip(A[r],A[c])]
    return res%P
def trim(a):
    while a and not a[-1]: a.pop()
    return a
def interpolate(f,deg):
    coef=[0]*(deg+1)
    for x in range(deg+1):
        num=[1]; den=1
        for z in range(deg+1):
            if z!=x:
                num=[(a-z*b)%P for a,b in zip([0]+num,num+[0])]; den=den*(x-z)%P
        c=f(x)*pow(den,P-2,P)%P
        coef=[(a+c*b)%P for a,b in zip(coef,num+[0]*(deg+1-len(num)))]
    return trim(coef)
def gcd(a,b):
    a,b=a[:],b[:]
    while b:
        while len(a)>=len(b):
            f=a[-1]*pow(b[-1],P-2,P)%P; sh=len(a)-len(b)
            for i,c in enumerate(b): a[sh+i]=(a[sh+i]-f*c)%P
            trim(a)
        a,b=b,a
    return a

def special_forms_3_3():
    """On a line T0 + t T1 of middle forms, no root of the 6x6 minor of delta_1 is a root of the
    determinant of the middle form."""
    d=3; FT=Forms(d,6); W=basis(d,4); M=basis(d,3)
    def columns(T):
        out=[]
        for i in range(d):
            for a in basis(d,2):
                D=[a if j==i else {} for j in range(d)]
                out.append({(x,j):v for x in range(d) for j,w in enumerate(W)
                    if (v:=(FT.value(T,mul(D[x],w))+FT.value(T,mul({(x,):1},der(D,w))))%P)})
        return out
    T0={n:random.randrange(P) for n in FT.phis}; T1={n:random.randrange(P) for n in FT.phis}
    c0,c1=columns(T0),columns(T1)
    E=Ech(); cols=[i for i in range(len(c0)) if E.add(c0[i])]
    F=Ech(); rows=[]
    for key in sorted(set().union(*c0)):
        if F.add({j:c0[i][key] for j,i in enumerate(cols) if c0[i].get(key)}): rows.append(key)
    f=interpolate(lambda t: det([[(c0[i].get(k,0)+t*c1[i].get(k,0))%P for i in cols] for k in rows]),6)
    g=interpolate(lambda t: det([[FT.value({n:(T0[n]+t*T1[n])%P for n in T0},mul(a,b)) for b in M]
        for a in M]),8)
    return len(cols), len(rows), len(f)-1, len(g)-1, len(gcd(f,g))-1

def main():
    random.seed(1)
    ok = True
    cases = [(2,3),(2,4),(2,5),(2,6),(2,7),(3,2),(3,3),(3,4),(4,2),(4,3),(5,2)]
    if "--long" in sys.argv:
        cases += [(2,8),(3,5),(4,4),(5,3),(6,2)]
    for d, m in cases:
        FT = Forms(d, 2*m)
        T = {n: random.randrange(P) for n in FT.phis}
        w = lambda n: len(basis(d, n))
        for s in range(1, 2*m-1):
            N = Forms(d, 2*m-s).dim
            r = rank_delta(d, m, s, T, FT)
            expected = min(N, d*w(s+1) - w(s))
            ok = ok and r == expected
            note = "" if r == N else "  obstructed: %d" % (N - r)
            print(f"d={d} m={m} degree={2*m-s}: forms={N} rank={r} expected={expected}{note}",
                  flush=True)
    random.seed(2)
    ncols, nrows, df, dg, common = special_forms_3_3()
    ok = ok and (ncols, nrows, df, common) == (6, 6, 6, 0)
    print(f"d=3 m=3 special forms: minor {nrows}x{ncols} of degree {df}, det of degree {dg}, "
          f"common factor of degree {common}")
    print("checks ok" if ok else "FAILED")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
