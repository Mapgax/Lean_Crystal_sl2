# The gl₂ reading of the corrected rule `Comp.odot`

Lean: `CrystalSL2/Gl2Reading.lean`. Python cross-check: `scripts/gl2_reading.py`. `Comp` and `HarishChandra.lean` are unchanged.

## The reading

- **Vermas.** A string with start t is a gl₂ Verma module M(a, b) with t = a − b − 1. As a vector it is v_a ⊗ v_b in V_∞ ⊗ V_∞, the
  standard picture of Bernstein–Frenkel–Khovanov, Brundan–Kleshchev and Frenkel–Khovanov–Stroppel.
- **Shifts.** A shift ⟨e⟩ is a factor qᵉ. The triple (a, b, e) is the Lean type `GlVerma`.
- **Blocks and the wall.** Blocks are weight spaces ε_a + ε_b. The wall t = −1 is a = b.
- **L(1).** L(1) ⊗ – is V ⊗ –. It acts by f = Σ fᵢ through the quantum coproduct Δ f = f ⊗ K⁻¹ + 1 ⊗ f.
- **L(n).** L(n) ⊗ – follows from Clebsch–Gordan, S_{n+1} = F S_n − D S_{n−1}, where D is the determinant, (a, b) ↦ (a+1, b+1).

## Result: it matches, after a normalization

I searched over normalizations: the unit of the grading, separate shifts of the lower strings and of the wall, a q-power for D, a
global q-power per step, both coproduct conventions, and a shift of the translations into or out of the wall. Within the searched ranges, the
plain coproduct matches no choice of basis normalization.

It matches exactly once two shifts are fixed:

1. the lower strings (t ≤ −2, the antidominant Vermas) carry ⟨1⟩;
2. the translation out of the wall carries ⟨1⟩, that is, the other graded lift of that translation.

D carries no shift, and one unit of q is one unit of the chapter's shift. After this the rule (`glF`) is simple:

- f_a ⊗ 1 gains q exactly when it enters the wall, (a, a+1) → (a+1, a+1);
- 1 ⊗ f_b gains q exactly when it leaves the wall downwards, (a, a) → (a, a+1).

Up to rescaling the basis, this is the search's normalized form; the search found four equivalent forms, which differ only in how the
wall string is normalized.

**What is proved, and what is checked:**
- `toComp_glF`, proved for all (a, b, e): forgetting a + b turns `glF` into `Comp.odot 1`, shifts included.
- `toComp_glD`: the determinant is invisible to sl₂.
- `GlValid.of_mem_glF`: the normalization stays valid.
- `glOdot_check`, by `decide` in Lean for m ≤ 3 and starts −4…4: the gl₂ recursion F S_{m+1} = S_{m+2} + D S_m holds for the lifts
  of `Comp.odot`. This recursion keeps track of a + b.
- Python: the full recursion reproduces `Comp.odot` for n ≤ 8 and starts −8…8, with 0 failures.

The step to all n needs nothing new. `Comp.odot` already satisfies the sl₂ form of the recursion (`Comp.odotUnion_one_odot`), and
`toComp` turns F into `Comp.odot 1` and D into the identity. What is only checked on a range is the stronger gl₂ form, which keeps
a + b.

## What it means

- **The rule is not an ad hoc choice.** `Comp.odot` is the action of gl₂'s L(n) on V_∞ ⊗ V_∞ through the quantum coproduct, up to
  the two normalizations above. Both are choices of graded lift: which Verma in a block counts as unshifted, and which adjoint is
  used for the translation out of the wall. The dissertation's Id ⊕ Id⟨2⟩ is the symmetric Id⟨−1⟩ ⊕ Id⟨1⟩, shifted by ⟨1⟩.
- **Associativity.** `Comp.monoidalAt` says that L(n) ⊗ – acts through the representation ring of gl₂. In Lean it already follows
  from the L(1)-recursion by induction (Clebsch–Gordan for Chebyshev polynomials). The gl₂ reading explains why that recursion
  holds: V ⊗ – is a single operator F, and Sym^n is a polynomial in F and D. Strictly this is not coassociativity of Δ. It is that
  Rep(gl₂) acts through one coproduct, of which coassociativity is the general form.
- **The failure of the literal algorithm (`HC.not_monoidalAt`).** The literal algorithm gives a shift to only one of the two
  strings of a block. That does not look like a coproduct of this form. This is a guess; see Open.

## Open

- A Lean proof of the gl₂ recursion for all m. It needs the `gain` arithmetic again.
- Comparison with Stroppel's graded category O for gl₂, to confirm that the two normalizations are the standard graded lifts. I
  cite this from memory, unchecked.
- Whether the literal algorithm's shifts fail every normalization. I have not tested this.
