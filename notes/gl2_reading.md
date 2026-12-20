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

**Where `glF` comes from.** `GlN.glF_eq_coprodF` proves that `glF` is the step of the quantum coproduct
Δ f = f ⊗ K⁻¹ + 1 ⊗ f on V_∞ ⊗ V_∞ (`GlN.coprodF_two`), times q on the steps that leave the wall. The second normalization is
exactly that factor.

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

**Sources.** C. Stroppel, *Category O: gradings and translation functors*, J. Algebra 268 (2003) 301–326, §8 (semiregular case).
I could not reach that paper. I read its generalization, arXiv:2106.12114 (*BGG category O and ℤ-graded representation theory*,
v2), which says which of its results generalize Stroppel's Theorems 8.1, 8.2 and 8.4. Below, "stated" means stated there;
"derived" means my own deduction from stated results.

**Conventions.**
- arXiv:2106.12114, §1 (stated): M⟨k⟩_d = M_{d−k}, so ⟨1⟩ moves a module one degree up. Simples sit in degree 0, and a graded
  Verma has its simple head in degree 0 (Lemma 1.12). Composition factors of a graded Verma below the head carry ⟨k⟩ with k ≥ 0
  (Corollary 2.8).
- The dissertation and this repo (`HarishChandra.lean`, before `SignedComp`): M⟨k⟩_n = M_{n+k}, the opposite sign. So
  dissertation ⟨k⟩ = paper ⟨−k⟩. Below, ⟨k⟩ₚ is the paper's convention and ⟨k⟩_d the dissertation's.

**The sl₂ facts.** W_λ = {1, s}, regular block {Δ(0) dominant, Δ(s·0) antidominant}, wall Verma Δ(λ), which is simple and
projective.
- Theorem 4.5 (stated, specialized): θ^on Δ(0) ≅ Δ(λ) and θ^on Δ(s·0) ≅ Δ(λ)⟨−1⟩ₚ; θ^out P(λ) ≅ P(s·0).
- Theorem 4.3 (stated): adjoint pairs (θ^on, θ^out⟨−1⟩ₚ) and (θ^out, θ^on⟨1⟩ₚ). Shifting the second pair by ⟨−1⟩ₚ gives
  θ^out⟨−1⟩ₚ ⊣ θ^on⟨2⟩ₚ. So θ̃ := θ^out⟨−1⟩ₚ is the right adjoint of θ^on, and its own right adjoint is θ^on⟨2⟩ₚ:
  θ^on ⊣ θ̃ ⊣ θ^on⟨2⟩ₚ. No lift of θ^out is a two-sided adjoint of θ^on; left and right adjoint differ by ⟨2⟩. (An earlier version
  of this note said "two-sided adjoint". That was a mistake in shifting the adjunction.)
- Derived: P(s·0) is the big projective, with graded Verma flag Δ(s·0) on top and Δ(0)⟨1⟩ₚ below (graded BGG reciprocity, Lemma
  2.3, with Corollaries 2.6 and 2.8). Hence θ^on θ^out Δ(λ) ≅ Δ(λ)⟨−1⟩ₚ ⊕ Δ(λ)⟨1⟩ₚ. This is the symmetric form Id⟨−1⟩ ⊕ Id⟨1⟩
  that I quoted earlier from memory. The paper does not state it; it follows from what the paper states.

**The two normalizations, with signs (derived).** Read `Comp` in the dissertation's convention:
1. A lower string (t ≤ −2) with `Comp` shift e is Δ(s·0)⟨e + 1⟩_d = Δ(s·0)⟨−e − 1⟩ₚ. Check: `Comp` sends the antidominant (−2, e)
   to the wall with gain 2 and the dominant (0, e) with gain 0. Theorem 4.5 gives θ^on(Δ(s·0)⟨−1⟩ₚ) = Δ(λ)⟨−2⟩ₚ = Δ(λ)⟨2⟩_d.
2. The translation out of the wall in `Comp` is θ̃ = θ^out⟨−1⟩ₚ, the right adjoint of θ^on, and not the paper's standard θ^out.
   Check: θ^out⟨−1⟩ₚ Δ(λ) has the Vermas Δ(0) and Δ(s·0)⟨−1⟩ₚ. By 1. these are the `Comp` labels (0, 0) and (−2, 0), as
   `Comp.odot 1 (−1, 0)` says. Composing, θ^on θ^out⟨−1⟩ₚ = Id ⊕ Id⟨−2⟩ₚ = Id ⊕ Id⟨2⟩_d, which is the dissertation's rule.

So, in the dissertation's convention, `Comp` is graded translation with two choices: the antidominant Verma is counted as the
standard one shifted by ⟨1⟩_d, and the functor out of the wall is the right adjoint θ̃ of θ^on. In the dissertation's
convention, θ^on ⊣ θ̃ ⊣ θ^on⟨−2⟩_d. This is the dissertation's own statement: T̃₀⁻¹ is left adjoint to T̃₋₁⁰, and T̃₀⁻¹⟨−2⟩
is right adjoint to it (Kor. `rechts-adjungtion`, Ch. 6). Both choices have the size and the sign
that the gl₂ search found. The one assumption I have not verified against the text is the identification of the paper's
antidominant indexing (its Remark 2.5 reindexes from its reference [8]) with "s·0 is antidominant"; I took it from
θ^out P(λ) ≅ P(s·0), which forces P(s·0) to be the big projective.

## Every vertex

`Comp` and the gl₂ reading give one shift per component (a graded module), so every vertex of a component carries it. They agree
on every vertex (`scripts/vertex_check.py`, n ≤ 8, starts −1…8, vertices 0…19).

The literal algorithm shifts single vertices. `HC_component_shift` proves, for all n, components and vertices, and every chapter
input (start ≥ −1, no shifts): the literal shift of a vertex is the `Comp` shift of its component if the vertex has weight ≤ −1,
and 0 above. So the literal algorithm is `Comp` cut off at the wall. They differ exactly on the vertices of weight ≥ 0 of the
components that gain a shift: 1550 of 9000 vertices in the checked range, for example the vertex of weight 0 of the component
(−1, ⟨2⟩) of L(2) ⊙ HC₀,₀ (`Comp.example_L2`), or the whole component 0 of L(3) ⊙ HC₀,₀ (`Comp.example_L3`).

## Open

- Stroppel's §8 itself, which I could not reach; the antidominant indexing noted above.
