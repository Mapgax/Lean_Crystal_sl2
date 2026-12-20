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
- `gl_recursion`, proved for all m and all starts and shifts: the gl₂ recursion F S_{m+1} = S_{m+2} + D S_m holds for the lifts
  `liftOdot` of `Comp.odot` (`map_toComp_liftOdot`). This recursion keeps track of a + b. The proof: a valid gl₂ label is
  determined by its `Comp` label together with a + b (`unCode_code`); both sides have constant a + b; so the identity reduces to
  `Comp.odotUnion_one_odot`.
- Python: the full recursion reproduces `Comp.odot` for n ≤ 8 and starts −8…8, with 0 failures.

So `Comp.odot` is, for every n, the image of gl₂'s L(n) acting through the normalized coproduct.

## What it means

- **The rule is not an ad hoc choice.** `Comp.odot` is the action of gl₂'s L(n) on V_∞ ⊗ V_∞ through the quantum coproduct, up to
  the two normalizations above. Both are choices of graded lift: which Verma in a block counts as unshifted, and which adjoint is
  used for the translation out of the wall. The dissertation's Id ⊕ Id⟨2⟩ is the symmetric Id⟨−1⟩ ⊕ Id⟨1⟩, shifted by ⟨1⟩.
- **Associativity.** `Comp.monoidalAt` says that L(n) ⊗ – acts through the representation ring of gl₂. In Lean it already follows
  from the L(1)-recursion by induction (Clebsch–Gordan for Chebyshev polynomials). The gl₂ reading explains why that recursion
  holds: V ⊗ – is a single operator F, and Sym^n is a polynomial in F and D. Strictly this is not coassociativity of Δ. It is that
  Rep(gl₂) acts through one coproduct, of which coassociativity is the general form.
- **The literal algorithm fits no normalization.**
  - Python (`scripts/literal_vs_gl2.py`): over 777 924 normalizations of the family above (both coproduct conventions, κ ∈ {1, 2},
    c_low, c_wall ∈ −4…4, g, p, w_out, w_in ∈ −3…3) none reproduces the literal algorithm for n ≤ 6, starts −6…6. The best fails
    39 of 91 cases.
  - Lean, for every normalization at once (`HC_not_monoidalAt_relabel`): every normalized gl₂ rule satisfies L(1)L(2) = L(3) + L(1)
    (`gl_recursion`). The literal algorithm violates it at HC₀,₀ in block 0, with labels ⟨0⟩, ⟨0⟩ against ⟨0⟩, ⟨2⟩, and no injective
    relabelling of (start, shift) removes that: two equal labels stay equal.

## Comparison with Stroppel's graded category O

Source: C. Stroppel, *Category O: gradings and translation functors*, J. Algebra 268 (2003) 301–326, §8 (semiregular case). I
could not open that paper; I read the generalization in arXiv:2106.12114 (*BGG category O and ℤ-graded representation theory*,
v2), which states which of its results generalize Stroppel's Theorems 8.1, 8.2 and 8.4. Its convention: M⟨k⟩_d = M_{d−k}.

What it says, specialized to sl₂, W_λ = {1, s}:
- Theorem 4.5: θ^on Δ(x·0) ≅ Δ(x·λ), and θ^on Δ(xs·0) ≅ Δ(x·λ)⟨−1⟩. So of the two Vermas of a block, the one of the longer element
  (the antidominant one, our lower string) is off by one shift from the other under the standard lift.
- Theorem 4.3: adjoint pairs (θ^on, θ^out⟨−1⟩) and (θ^out, θ^on⟨1⟩). So the standard lift θ^out is one shift away from the lift
  that is a two-sided adjoint of θ^on.
- Corollary 4.6: θ^out θ^on ≅ θ_s. The composite θ^on θ^out on the wall is not stated there.

Comparison with our normalizations:
- **Lower strings ⟨1⟩.** This is exactly the one-step offset of Theorem 4.5: shifting the antidominant Verma by one makes θ^on send
  both Vermas of the block to the same graded wall Verma. Match in kind and size.
- **Translation out of the wall ⟨1⟩.** This is exactly the one-step gap of Theorem 4.3 between the standard θ^out and the shifted
  adjoint. Match in kind and size.
- **Signs: not verified.** Whether our ⟨1⟩ is the paper's ⟨1⟩ or ⟨−1⟩ depends on matching our q-grading to the paper's
  M⟨k⟩_d = M_{d−k}, and on which coproduct convention corresponds to the paper's grading. I have not done that.
- The symmetric form θ^on θ^out ≅ Id⟨1⟩ ⊕ Id⟨−1⟩, which I quoted earlier from memory, is not in the parts of arXiv:2106.12114 that
  were read. It is still unverified.

## Open

- The signs of the two shifts against Stroppel's grading convention, and θ^on θ^out ≅ Id⟨1⟩ ⊕ Id⟨−1⟩, from Stroppel's paper
  itself.
- A per-vertex comparison: the tests above compare only the first-vertex shift of each component.
