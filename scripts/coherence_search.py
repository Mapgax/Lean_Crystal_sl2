"""SAT search for coherent associativity bijections of the action L(n) (.) X.

Standard library only; uses the `cadical` binary that ships with the Lean toolchain.
The condition that is tested is written down in notes/coherence.md.
"""
import itertools, os, subprocess, sys, tempfile, glob

CADICAL = sorted(glob.glob(os.path.expanduser("~/.elan/toolchains/*4.37.0-rc2/bin/cadical")))[0]

def block(t): return t if t >= -1 else -2 - t

def gain(n, s, t):
    d = n - block(s) - 2 - block(t)
    return d + (2 if s <= -2 else 0) if d >= 0 else 0

def cg(n, m, a, k):
    """Step k of the string a in L(n) x L(m)."""
    return (k, a) if k <= n - a else (n - a, k + 2 * a - n)

def strings(n, m):
    """(i, j) -> (a, k)."""
    return {cg(n, m, a, k): (a, k) for a in range(min(n, m) + 1) for k in range(n + m - 2 * a + 1)}

STR = {}
def st(n, m):
    if (n, m) not in STR:
        d = strings(n, m); assert len(d) == (n + 1) * (m + 1)
        # cross-check with the tensor product rule for f
        for (i, j), (a, k) in d.items():
            nxt = ((i + 1, j) if i < n else None) if n - i > j else ((i, j + 1) if j < m else None)
            assert nxt == (cg(n, m, a, k + 1) if k < n + m - 2 * a else None)
        STR[n, m] = d
    return STR[n, m]

def wt(n, i): return n - 2 * i

def left_shift(n, m, s, x):
    a, k = st(n, m)[x]; r = n + m - 2 * a
    return gain(r, s, s + wt(r, k))

def right_shift(n, m, s, x):
    i, j = x; u = s + wt(m, j)
    return gain(m, s, u) + gain(n, u, u + wt(n, i))

def rank(n, m, s, i, j):
    """Closed formula: position of u = s + m - 2j among the intermediate starts with the same end,
    ordered by the distance |u + 1| from the wall, the lower one first."""
    if s + m - 2 * j <= -1:
        return max(0, j - max(0, i + j - n, s + m + 2 - j))
    return min(m, i + j, s + m + 1 - j) - j

def alpha_inv(n, m, s, i, j):
    """(i, j) in L(n) (.) (L(m) (.) X)  ->  (a, k) in the sum of the L(n + m - 2a) (.) X."""
    a = rank(n, m, s, i, j)
    return a, i + j - a

def check_formula(N, W):
    """Bijective, label preserving, and the (inverse) pentagon, for n, m, p <= N and |s| <= W."""
    for n, m, s in itertools.product(range(N + 1), range(N + 1), range(-W, W + 1)):
        img = {alpha_inv(n, m, s, i, j) for (i, j) in st(n, m)}
        assert img == set(st(n, m).values())
        for x in st(n, m):
            a, k = alpha_inv(n, m, s, *x)
            assert left_shift(n, m, s, cg(n, m, a, k)) == right_shift(n, m, s, x)
        us = {}
        for i, j in st(n, m): us.setdefault(i + j, []).append((i, j))
        for l in us.values():
            l.sort(key=lambda x: (abs(s + m - 2 * x[1] + 1), s + m - 2 * x[1]))
            assert [rank(n, m, s, *x) for x in l] == list(range(len(l)))
    for n, m, p, s in itertools.product(range(N + 1), range(N + 1), range(N + 1), range(-W, W + 1)):
        for e, f, g in itertools.product(range(n + 1), range(m + 1), range(p + 1)):
            a, k = alpha_inv(n, m, s + p - 2 * g, e, f)
            c, l = alpha_inv(n + m - 2 * a, p, s, k, g); k, g1 = cg(n + m - 2 * a, p, c, l)
            x = cg(n, m, a, k) + (g1,)
            b, j = alpha_inv(m, p, s, f, g)
            c, l = alpha_inv(n, m + p - 2 * b, s, e, j); e1, j = cg(n, m + p - 2 * b, c, l)
            assert x == (e1,) + cg(m, p, b, j), (n, m, p, s, e, f, g)
    return True

class CNF:
    def __init__(self): self.nv = 0; self.cl = []; self.var = {}; self.dom = {}
    def new(self): self.nv += 1; return self.nv
    def sigma(self, n, m, s, x):
        """Possible images y of x under sigma_{n,m,s}, with their variables."""
        key = (n, m, s)
        if key not in self.dom:
            pts = list(st(n, m)); d = {p: {} for p in pts}; inv = {p: [] for p in pts}
            for p in pts:
                for q in pts:
                    if wt(n, p[0]) + wt(m, p[1]) == wt(n, q[0]) + wt(m, q[1]) and \
                       left_shift(n, m, s, p) == right_shift(n, m, s, q):
                        v = self.new(); d[p][q] = v; inv[q].append(v); self.var[v] = (n, m, s, p, q)
            for lits in [list(e.values()) for e in d.values()] + list(inv.values()):
                assert lits, ("no label preserving bijection", key)
                self.cl.append(lits)
                self.cl += [[-a, -b] for a, b in itertools.combinations(lits, 2)]
            self.dom[key] = d
        return self.dom[key][x]

    def pentagon(self, n, m, p, s):
        R = {}
        for t in itertools.product(range(n + 1), range(m + 1), range(p + 1)):
            e, f, g = t; r = {}
            def out(v): return r.setdefault(v, None) or r.__setitem__(v, self.new()) or r[v]
            # ((E(x)F)(x)G).X -> (E(x)F).(G.X) -> E.(F.(G.X))
            a, k = st(n, m)[e, f]; q = n + m - 2 * a
            for (k2, g2), v1 in self.sigma(q, p, s, (k, g)).items():
                ef = cg(n, m, a, k2)
                for (e3, f3), v2 in self.sigma(n, m, s + wt(p, g2), ef).items():
                    self.cl.append([-v1, -v2, out((e3, f3, g2))])
            # (E(x)(F(x)G)).X -> E.((F(x)G).X) -> E.(F.(G.X))
            b, j = st(m, p)[f, g]; q = m + p - 2 * b
            for (e2, j2), v1 in self.sigma(n, q, s, (e, j)).items():
                fg = cg(m, p, b, j2)
                for (f3, g3), v2 in self.sigma(m, p, s, fg).items():
                    self.cl.append([-v1, -v2, out((e2, f3, g3))])
            self.cl += [[-x, -y] for x, y in itertools.combinations(r.values(), 2)]

    def solve(self):
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as h:
            h.write("p cnf %d %d\n" % (self.nv, len(self.cl)))
            for c in self.cl: h.write(" ".join(map(str, c)) + " 0\n")
        o = subprocess.run([CADICAL, "-q", h.name], capture_output=True, text=True); os.unlink(h.name)
        assert o.returncode in (10, 20), o
        if o.returncode == 20: return None
        return {int(x) for l in o.stdout.splitlines() if l[0] == "v" for x in l[1:].split() if int(x) > 0}

def test(insts):
    c = CNF()
    for i in insts: c.pentagon(*i)
    return c, c.solve()

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    starts = range(-int(sys.argv[2]), int(sys.argv[2]) + 1) if len(sys.argv) > 2 else (-2, -1, 0)
    tr = list(itertools.product(range(1, N + 1), repeat=3))
    print("single instances (n, m, p, s) that are UNSAT:")
    bad = [(n, m, p, s) for n, m, p in tr for s in starts if test([(n, m, p, s)])[1] is None]
    print(bad)
    c, sol = test([(n, m, p, s) for n, m, p in tr for s in starts])
    print("all together:", "UNSAT" if sol is None else "SAT", c.nv, "vars", len(c.cl), "clauses")
    if sol is None and not bad:
        core = [(n, m, p, s) for n, m, p in tr for s in starts]
        for i in list(core):
            rest = [x for x in core if x != i]
            if test(rest)[1] is None: core = rest
        print("minimal core:", core)
    print("closed formula, n, m, p <= 5, |s| <= 14:", check_formula(5, 14))
    W = 7
    c, sol = test([(n, m, p, s) for n, m, p in tr for s in range(-W, W + 1)])
    same = []
    for (n, m, s), d in c.dom.items():
        if n <= N and m <= N and abs(s) <= W:
            for y in st(n, m):
                x = cg(n, m, *alpha_inv(n, m, s, *y)); same.append(d[x][y])
    c.cl.append([-v for v in same])
    print("another solution for n, m <= %d, |s| <= %d:" % (N, W), "none" if c.solve() is None else "exists")
