"""Does any gl2 normalization reproduce the literal chapter algorithm (HC.odot)?

The literal algorithm on a start-only input (s, 0): component j starts at t = s + n - 2j and its first
vertex gets the shift 2(n - j) when t <= -1 (steps 2(A)-(D)), else 0. This reimplementation was checked
against a Lean #eval of HC.loop/HC.step1 for n <= 6 and s in -6..6.

The search runs over the same normalization family as scripts/gl2_reading.py, extended by wall-local
shifts w_out, w_in: 777924 tuples. Result: no tuple matches; the best one fails 39 of 91 cases.
"""
import sys
from itertools import product
from collections import defaultdict

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import gl2_reading as G


def literal(n, s):
    return sorted((s + n - 2 * j, 2 * (n - j) if s + n - 2 * j <= -1 else 0) for j in range(n + 1))


def Fw(v, conv, wout, win):
    r = defaultdict(int)
    for (a, b, e), c in v.items():
        for (a2, b2, e2), c2 in G.F({(a, b, e): 1}, conv).items():
            r[(a2, b2, e2 + (wout if a - b - 1 == -1 else 0) + (win if a2 - b2 - 1 == -1 else 0))] += c * c2
    return {k: x for k, x in r.items() if x}


def gl2(n, s, conv, p, wout, win):
    S = [{(s + 1, 0, 0): 1}]
    S.append(Fw(S[0], conv, wout, win))
    for m in range(1, n):
        S.append(G.add(Fw(S[m], conv, wout, win), G.D(S[m - 1], p), -1))
    return S[n]


if __name__ == "__main__":
    cases = [(n, s) for n in range(7) for s in range(-6, 7)]
    best, hits, tried = (10 ** 9, None), [], 0
    for z in product((0, 1), (1, 2), range(-4, 5), range(-4, 5), *[range(-3, 4)] * 4):
        conv, kappa, clow, cwall, g, p, wout, win = z
        tried += 1
        f = 0
        for n, s in cases:
            if G.to_comp(gl2(n, s, conv, p, wout, win), s, kappa, clow, cwall, g, n) != literal(n, s):
                f += 1
                if f > best[0]:
                    break
        if f < best[0]:
            best = (f, z)
        if f == 0:
            hits.append(z)
    print("tried", tried, "exact matches", len(hits), "best", best, "of", len(cases))
