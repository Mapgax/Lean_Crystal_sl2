"""Vertex-by-vertex comparison of the literal algorithm HC.odot with Comp.odot and the gl2 reading.

Comp.odot and the gl2 reading give one shift per component (a graded module), so every vertex of a
component carries that shift. The literal algorithm shifts single vertices: those of weight <= -1.
For chapter inputs (start s >= -1, no shifts), n <= 8, starts -1..8 and vertices 0..19, this checks:
  literal shift of vertex v of component j = (Comp shift of component j) if its weight <= -1, else 0.
Lean proves the same for all n, j, v, s >= -1 (Kashiwara.HC_component_shift); the per-vertex output of
HC.loop was also cross-checked by #eval for n <= 8, starts -8..8.
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import gl2_reading as G


def literal_vertices(n, s, V=20):
    out = []
    for j in range(n + 1):
        t = s + n - 2 * j
        out.append((t, tuple(2 * (n - j) if t <= -1 and t + v <= -1 else 0 for v in range(V))))
    return sorted(out)


if __name__ == "__main__":
    V, tot, differ, rule_fail = 20, 0, 0, []
    for n in range(9):
        for s in range(-1, 9):
            assert sorted(G.normalized_odot(n, s)) == sorted(G.comp_odot(n, s))
            for (t, ls), (t2, e) in zip(literal_vertices(n, s, V), sorted(G.comp_odot(n, s))):
                assert t == t2
                for v in range(V):
                    tot += 1
                    differ += ls[v] != e
                    if ls[v] != (e if t + v <= -1 else 0):
                        rule_fail.append((n, s, t, v))
    print("vertices", tot, "| gl2 == Comp on every vertex | literal != Comp on", differ,
          "| failures of the weight <= -1 rule:", rule_fail)
