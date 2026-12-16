# Is the action ⊙ on crystals coherent?

**Answer: yes.** There is an explicit family of bijections α that preserves starts and shifts and satisfies the pentagon and the
unit laws. It is proved in Lean for all n, m, p and all starts: `alpha_isCoherent` in `CrystalSL2/Coherence.lean`.

Convention: M⟨k⟩_n = M_{n+k}, so the shifts are ⟨2i−2⟩, as in `Comp.odot`. The wall is −1.

## The statement

**Objects.** A component X is a pair (start s, shift). `Odot n X` is the family of the n + 1 components of L(n) ⊙ X, indexed by
the elements k of L(n). Component k starts at s + n − 2k.

**Unknowns.** For all n, m, X a bijection

    α_{n,m,X} : ⨆_a L(n+m−2a) ⊙ X  →  L(n) ⊙ (L(m) ⊙ X),   0 ≤ a ≤ min(n, m),

which preserves start and shift. Both sides have (n+1)(m+1) components. We assume that α depends on X only through its start:
shifting X shifts both sides equally.

**Fixed data.** The crystal isomorphism `cg n m` : ⨆_a L(n+m−2a) ≅ L(n) ⊗ L(m), for all n and m
(`cgCrystalIso` in Lean). It is unique, because the summands are pairwise different and have no automorphisms (this argument is not in Lean). The associativity of ⊗ is the identity on triples.

**Other crystals.** For a sum of irreducible crystals, α is taken on each summand. This is naturality for strict isomorphisms. It also
settles repeated summands, as in L(n) ⊗ L(m) ⊗ L(p): each copy is identified with L(r) in only one way, so α is the same on every copy.

**Pentagon.** For E = L(n), F = L(m), G = L(p) and X, these two maps agree on every triple (e, f, g):

    ((E⊗F)⊗G)⊙X → (E⊗F)⊙(G⊙X) → E⊙(F⊙(G⊙X))      α_{E⊗F,G,X}, then α_{E,F,G⊙X}
    (E⊗(F⊗G))⊙X → E⊙((F⊗G)⊙X) → E⊙(F⊙(G⊙X))      α_{E,F⊗G,X}, then id ⊙ α_{F,G,X}

Three crystals and X are enough. The pentagon with four crystals concerns ⊗ alone, where it is trivial.

**Units.** α is `cg` if n = 0 or m = 0.

## The solution

An element (i, j) on the right is a path of starts s → u → t with u = s + m − 2j. Fix s and t. Order the possible u by their
distance |u + 1| from the wall, and take the lower one first if two are equally far. **α sends the component a to the a-th u**, counted from 0.

Example: L(1) ⊗ L(1) and t = s. The trivial summand L(0) has a = 1, the summand L(2) has a = 0. For s ≥ −1, L(0) goes to the path over s + 1
and L(2) to the path over s − 1. For s ≤ −2 it is the other way round.

## Search

`python3 scripts/coherence_search.py 3` (standard library and the SAT solver that comes with Lean):

- n, m, p ≤ 3 and s ∈ {−2, −1, 0}: satisfiable. So there is no unsatisfiable core.
- The closed formula was tested for n, m, p ≤ 5 and |s| ≤ 14 before the proof.
- **Uniqueness, by computation only:** if the pentagon is imposed for 1 ≤ n, m, p ≤ 3 and |s| ≤ 7, then no other solution exists for n, m ≤ 3 and
  |s| ≤ 7. A general proof of uniqueness is missing.
- The preservation of shifts alone does not determine α. For s ≥ 0 and L(1) ⊗ L(1) both bijections preserve them, and the pentagon selects one.

## Comparison with Kor. 6.4.3

The corollary says that the action on graded modules cannot be strictly associative. Its proof uses that L(1) is its own dual: L(1) ⊗̃ −
would be its own left and right adjoint. Crystals have no such duality (`not_dual`, `no_selfDuality` in `Finite.lean`), so the argument does not
apply to them. The two results are compatible.

## Limits

- The result concerns sets of components, with bijections as isomorphisms. It does not give a coherent action on modules.
- Morphisms between crystals are strict here: on each component they are an isomorphism or 0. The weaker partial morphisms of
  `PartialHom.lean` can cut a string into pieces, and naturality for them is not claimed.
