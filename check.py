"""Checks for the note. Arithmetic modulo a large prime, random choices with fixed seed."""
import itertools, random
P = 1000003
random.seed(7)

def add(a, b, c=1):
    o = dict(a)
    for k, v in b.items():
        o[k] = (o.get(k, 0) + c * v) % P
        if not o[k]:
            del o[k]
    return o

class Echelon:
    """Incremental row echelon form, remembering how each row was combined."""
    def __init__(self):
        self.piv = {}
    def reduce(self, row, tag):
        row = {k: v % P for k, v in row.items() if v % P}
        while row:
            m = max(row)
            if m not in self.piv:
                break
            f = row[m]
            pr, pt = self.piv[m]
            row, tag = add(row, pr, -f), add(tag, pt, -f)
        return row, tag
    def insert(self, row, tag=None):
        row, tag = self.reduce(row, tag or {})
        if not row:
            return False
        m = max(row)
        i = pow(row[m], P - 2, P)
        self.piv[m] = ({k: v * i % P for k, v in row.items()}, {k: v * i % P for k, v in tag.items()})
        return True
    def coords(self, row):
        rest, tag = self.reduce(row, {})
        assert not rest, "not in span"
        return {k: (-v) % P for k, v in tag.items()}

def rank(rows):
    e = Echelon()
    return sum(e.insert(r) for r in rows)

def lyndon(d, n):
    return [w for w in itertools.product(range(d), repeat=n)
            if all(w < w[i:] + w[:i] for i in range(1, n))]

def br(a, b):
    o = {}
    for u, x in a.items():
        for v, y in b.items():
            o[u + v] = (o.get(u + v, 0) + x * y) % P
            o[v + u] = (o.get(v + u, 0) - x * y) % P
    return {k: v for k, v in o.items() if v}

_B = {}
def lie(w):
    if w not in _B:
        if len(w) == 1:
            _B[w] = {w: 1}
        else:
            i = next(i for i in range(1, len(w))
                     if all(w[i:] < w[i:][j:] + w[i:][:j] for j in range(1, len(w) - i)))
            _B[w] = br(lie(w[:i]), lie(w[i:]))
    return _B[w]

def free(d, n):
    return [lie(w) for w in lyndon(d, n)]

def trace_form(d, n):
    """Random functional on words of length n: rotation invariant, reversal gives (-1)^n."""
    val = {}
    def rot(w):
        return min(w[i:] + w[:i] for i in range(len(w)))
    def phi(w):
        a, b, s = rot(w), rot(w[::-1]), (-1) ** n
        if a == b and s == -1:
            return 0
        sign = 1
        if b < a:
            a, sign = b, s
        if a not in val:
            val[a] = random.randrange(P)
        return sign * val[a] % P
    return phi

def pair(phi, u, v):
    return sum(c * e * phi(x + y) for x, c in u.items() for y, e in v.items()) % P

def brute_forms(d, n):
    """Dimension of symmetric invariant forms of total degree n, by solving the linear equations."""
    bs = {i: free(d, i) for i in range(1, n)}
    ech = {}
    for i in bs:
        ech[i] = Echelon()
        for k, b in enumerate(bs[i]):
            assert ech[i].insert(b, {k: 1})
    var = {}
    def V(i, a, j, b):
        return var.setdefault(min((i, a, j, b), (j, b, i, a)), len(var))
    for i in range(1, n):
        for a in range(len(bs[i])):
            for b in range(len(bs[n - i])):
                V(i, a, n - i, b)
    e = Echelon()
    r = 0
    for i in range(1, n):
        for j in range(1, n - i):
            k = n - i - j
            for a, x in enumerate(bs[i]):
                for y in bs[j]:
                    xy = ech[i + j].coords(br(x, y))
                    for c, z in enumerate(bs[k]):
                        yz = ech[j + k].coords(br(y, z))
                        row = {}
                        for p, u in xy.items():
                            row = add(row, {V(i + j, p, k, c): u})
                        for q, u in yz.items():
                            row = add(row, {V(i, a, j + k, q): u}, -1)
                        r += e.insert(row)
    return len(var) - r

def middle_data(d, m):
    """Rank of 'invariant form -> its middle block' and rank of the gl_d action at a random point."""
    Fm = free(d, m)
    words = list(itertools.product(range(d), repeat=2 * m))
    # basis of the functionals: one per admissible necklace
    def rot(w):
        return min(w[i:] + w[:i] for i in range(len(w)))
    reps = sorted({min(rot(w), rot(w[::-1])) for w in words})
    def block(phi):
        return {(a, b): pair(phi, Fm[a], Fm[b]) for a in range(len(Fm)) for b in range(a, len(Fm))}
    def indicator(r):
        return lambda w: 1 if r in (rot(w), rot(w[::-1])) else 0
    N = rank([block(indicator(r)) for r in reps])
    phi = trace_form(d, 2 * m)
    moved = []
    for i in range(d):
        for j in range(d):
            def act(w, i=i, j=j):
                return sum(phi(w[:k] + (j,) + w[k + 1:]) for k in range(len(w)) if w[k] == i) % P
            moved.append(block(act))
    return N, rank(moved)

def det(M):
    M, r = [row[:] for row in M], 1
    for c in range(len(M)):
        p = next((i for i in range(c, len(M)) if M[i][c]), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p], r = M[p], M[c], -r
        r = r * M[c][c] % P
        inv = pow(M[c][c], P - 2, P)
        for i in range(c + 1, len(M)):
            f = M[i][c] * inv % P
            M[i] = [(a - f * b) % P for a, b in zip(M[i], M[c])]
    return r % P

def action_det(d, m):
    """Determinants of a random g on V and of the induced map on F_m."""
    g = [[random.randrange(P) for _ in range(d)] for _ in range(d)]
    e = Echelon()
    Fm = free(d, m)
    for k, u in enumerate(Fm):
        assert e.insert(u, {k: 1})
    rows = []
    for u in Fm:
        image = {}
        for w, c in u.items():
            term = {(): c}
            for letter in w:
                term = {v + (i,): x * g[i][letter] % P for v, x in term.items() for i in range(d)}
            image = add(image, term)
        co = e.coords(image)
        rows.append([co.get(k, 0) for k in range(len(Fm))])
    return det(g), det(rows)

def quotient(d, t):
    """Build F/rad B explicitly and verify the axioms. Returns graded dimensions."""
    phi = trace_form(d, t + 1)
    F = {i: free(d, i) for i in range(1, t + 1)}
    keep = {}
    for i in F:
        e = Echelon()
        keep[i] = [u for u in F[i] if e.insert({k: pair(phi, u, v) for k, v in enumerate(F[t + 1 - i])})]
    basis = [(i, u) for i in F for u in keep[i]]
    ech = {}
    for i in F:
        ech[i] = Echelon()
        for n, (j, u) in enumerate(basis):
            if j == i:
                assert ech[i].insert({k: pair(phi, u, v) for k, v in enumerate(F[t + 1 - i])}, {n: 1})
    def bracket(a, b):
        i, u = basis[a]
        j, v = basis[b]
        if i + j > t:
            return {}
        w = br(u, v)
        return ech[i + j].coords({k: pair(phi, w, z) for k, z in enumerate(F[t + 1 - i - j])})
    n = len(basis)
    C = [[bracket(a, b) for b in range(n)] for a in range(n)]
    G = [[pair(phi, u, v) if i + j == t + 1 else 0 for j, v in basis] for i, u in basis]
    def brv(x, y):
        o = {}
        for a, s in x.items():
            for b, r in y.items():
                o = add(o, C[a][b], s * r)
        return o
    def form(x, y):
        return sum(s * r * G[a][b] for a, s in x.items() for b, r in y.items()) % P
    E = [{a: 1} for a in range(n)]
    assert rank([{b: G[a][b] for b in range(n)} for a in range(n)]) == n, "degenerate"
    for a in range(n):
        for b in range(n):
            assert G[a][b] == G[b][a]
            assert add(C[a][b], C[b][a]) == {}
            for c in range(n):
                assert form(C[a][b], E[c]) == form(E[a], C[b][c]), "not invariant"
                jac = add(add(brv(C[a][b], E[c]), brv(C[b][c], E[a])), brv(C[c][a], E[b]))
                assert jac == {}, "Jacobi fails"
    return [len(keep[i]) for i in F]

def witt(d, n):
    return len(lyndon(d, n))

if __name__ == "__main__":
    print("invariant forms: brute force against d*w(n-1)-w(n)")
    for d, n in ((2, 6), (2, 8), (2, 10), (3, 6)):
        print(f"  d={d} degree={n}: brute={brute_forms(d, n)} formula={d * witt(d, n - 1) - witt(d, n)}", flush=True)
    print("middle block: rank (injective iff equal to formula) and gl_d orbit dimension")
    for d, m in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3)):
        N, orb = middle_data(d, m)
        print(f"  d={d} m={m}: rank={N} formula={d * witt(d, 2 * m - 1) - witt(d, 2 * m)} orbit={orb} parameters={N - orb}", flush=True)
    print("action on F_m: det = det(g)^e with e = m*w(m)/d")
    for d, m in ((2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3)):
        dg, dm = action_det(d, m)
        e = m * witt(d, m) // d
        assert dm == pow(dg, e, P)
        print(f"  d={d} m={m}: e={e} ok", flush=True)
    print("explicit algebras, all axioms verified")
    for d, t in ((2, 5), (2, 7), (2, 9), (3, 3), (3, 5)):
        dims = quotient(d, t)
        bound = [min(witt(d, i), witt(d, t + 1 - i)) for i in range(1, t + 1)]
        print(f"  d={d} t={t}: graded dims={dims} total={sum(dims)} bound attained={dims == bound}", flush=True)
