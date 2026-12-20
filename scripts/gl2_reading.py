"""Test the gl2 reading of the corrected rule `Comp.odot` (CrystalSL2/HarishChandra.lean).

A component (t, shift) is read as q^shift [M(a, b)], with t = a - b - 1 the sl2 label of the gl2
Verma module M(a, b), that is, the vector v_a (x) v_b of V_inf (x) V_inf.  L(1) (x) - is the action
of F = sum_i f_i through the quantum coproduct, L(n) (x) - follows from Clebsch-Gordan:
S_{n+1} = F S_n - D S_{n-1}, with D the determinant (a, b) -> (a+1, b+1).  The script searches for
normalizations (unit of the grading, shifts of the lower strings and of the wall, the q-power of D,
a global q-power per step) under which this reproduces Comp.odot exactly, shifts included.
"""
from collections import defaultdict
from itertools import product

def block(t): return t if t >= -1 else -2 - t
def gain(n, s, t):
    k, r = block(s), block(t)
    if r <= n - k - 2:
        return max(n - k - 2 - r, 0) + (2 if s <= -2 else 0)
    return 0
def comp_odot(n, s, a=0):
    return sorted((s + n - 2*j, a + gain(n, s, s + n - 2*j)) for j in range(n + 1))

assert comp_odot(2, -1) == sorted([(1, 0), (-1, 2), (-3, 0)])          # example_L2
assert comp_odot(3, -1) == sorted([(2, 0), (0, 2), (-2, 2), (-4, 0)])  # example_L3

def add(u, v, c=1):
    r = defaultdict(int)
    for k, x in u.items(): r[k] += x
    for k, x in v.items(): r[k] += c * x
    return {k: x for k, x in r.items() if x}

def F(v, conv):
    """sum_i f_i on V (x) V; conv 0: Delta f = f (x) K^-1 + 1 (x) f, conv 1: f (x) 1 + K^-1 (x) f."""
    r = defaultdict(int)
    for (a, b, e), c in v.items():
        if conv == 0:
            r[(a + 1, b, e + (b == a + 1) - (a == b))] += c
            r[(a, b + 1, e)] += c
        else:
            r[(a + 1, b, e)] += c
            r[(a, b + 1, e + (a == b + 1) - (a == b))] += c
    return {k: x for k, x in r.items() if x}

def D(v, p):
    return {(a + 1, b + 1, e + p): c for (a, b, e), c in v.items()}

def gl2_odot(n, s, conv, p):
    a, b = s + 1, 0                       # any lift with a - b - 1 = s
    S = [{(a, b, 0): 1}]
    S.append(F(S[0], conv))
    for m in range(1, n):
        S.append(add(F(S[m], conv), D(S[m - 1], p), -1))
    return S[n]

def to_comp(v, s, kappa, clow, cwall, g, n):
    c = lambda t: clow if t <= -2 else (cwall if t == -1 else 0)
    out = []
    for (a, b, e), mult in v.items():
        if mult < 0: return None
        t = a - b - 1
        sh = kappa * e + c(t) - c(s) + g * n
        out += [(t, sh)] * mult
    return sorted(out)

def test(conv, kappa, clow, cwall, g, p, N=6, starts=range(-5, 6)):
    bad = []
    for n in range(N + 1):
        for s in starts:
            mine = to_comp(gl2_odot(n, s, conv, p), s, kappa, clow, cwall, g, n)
            if mine != comp_odot(n, s):
                bad.append((n, s, mine, comp_odot(n, s)))
    return bad

def F_normalized(v):
    """The normalized rule found by the search below: Delta f = f (x) K^-1 + 1 (x) f, with the lower
    strings (t <= -2) shifted by <1> and the translation out of the wall shifted by <1>. Then
    f_a (x) 1 gains q exactly when it enters the wall, 1 (x) f_b exactly when it leaves it downwards."""
    r = defaultdict(int)
    for (a, b, e), c in v.items():
        r[(a + 1, b, e + (b == a + 1))] += c
        r[(a, b + 1, e + (a == b))] += c
    return {k: x for k, x in r.items() if x}

def normalized_odot(n, s):
    S = [{(s + 1, 0, 0): 1}]
    S.append(F_normalized(S[0]))
    for m in range(1, n):
        S.append(add(F_normalized(S[m]), D(S[m - 1], 0), -1))
    out = []
    for (a, b, e), mult in S[n].items():
        assert mult > 0
        t = a - b - 1
        out += [(t, e - (t <= -2) + (s <= -2))] * mult
    return sorted(out)

if __name__ == "__main__":
    hits = []
    for conv, kappa, clow, cwall, g, p in product((0, 1), (1, 2), range(-3, 4), range(-3, 4),
                                                range(-2, 3), range(-4, 5)):
        if not test(conv, kappa, clow, cwall, g, p, N=3):
            if not test(conv, kappa, clow, cwall, g, p):
                hits.append((conv, kappa, clow, cwall, g, p))
    print("exact matches (conv, kappa, c_low, c_wall, g, p):", hits)
    if not hits:
        best = min(product((0, 1), (1, 2), range(-3, 4), range(-3, 4), range(-2, 3), range(-4, 5)),
                   key=lambda z: len(test(*z)))
        print("best", best, "failures", len(test(*best)))
        for f in test(*best)[:8]: print("  n=%d s=%d gl2=%s comp=%s" % f)

    bad = [(n, s) for n in range(9) for s in range(-8, 9) if normalized_odot(n, s) != comp_odot(n, s)]
    print("normalized rule, n <= 8, starts -8..8, failures:", bad)
