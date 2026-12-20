# How SL(2, ℝ) fits the results

This note is for a reader who knows Harish-Chandra modules and Clebsch–Gordan but not Lean. Each claim is marked as one of:
- **[Lean]**: proved in this repository;
- **[checked]**: computed on a range;
- **[literature]**: stated in a cited source;
- **[derived]**: my deduction from cited results;
- **[reading]**: an interpretation, the dictionary that connects the combinatorics to SL(2, ℝ).

## 1. Which Harish-Chandra modules

Take G = SL(2, ℝ), K = SO(2), 𝔤 = 𝔰𝔩₂(ℂ). After the Cayley transform, 𝔨_ℂ becomes a Cartan subalgebra 𝔥. The K-types become
𝔥-weights, and the two remaining root vectors raise and lower the K-type by 2. Use the chapter's units: ρ = 1, α = 2, and L(n) is
the irreducible representation of dimension n + 1.

**[reading]** The objects of the chapter are the (𝔤, K)-modules whose K-types are bounded on one side, with integral
infinitesimal character. This is integral category O for 𝔰𝔩₂. A string with start t is the Verma module M(t) of extreme K-type t:
- **t ≥ 0, dominant.** M(t) is reducible. Its quotient is the finite-dimensional L(t), and its submodule is M(−2−t).
- **t = −1, the wall −ρ, infinitesimal character 0.** M(−1) is irreducible. It is the limit of discrete series.
- **t ≤ −2, antidominant.** M(t) is irreducible. It is a holomorphic or antiholomorphic discrete series representation, depending
  on the side.

The principal series is not covered. Its K-types are unbounded in both directions. It meets the chapter only through its
composition factors: the discrete series, the limits of discrete series and L(t).

- **Blocks** are infinitesimal characters. t and −2−t are linked by the dot action of the Weyl group (`Comp.block`). The
  parity of the K-types is constant on a block.
- **L(n) ⊙ –** is the projective functor "tensor with the finite-dimensional L(n)", which keeps (𝔤, K)-modules (𝔤, K)-modules.
  Its Verma flag is Clebsch–Gordan for Vermas: L(n) ⊗ M(s) has the Verma flag M(s+n), M(s+n−2), …, M(s−n). These are the starts
  s + n − 2j of every algorithm in the repository. Projecting to one block gives translation functors: onto the wall θ^on, out of
  the wall θ^out, and across the wall θ_s = θ^out θ^on.

## 2. The grading

The shifts ⟨k⟩ are not visible on the SL(2, ℝ)-modules themselves. They live in the graded (Koszul) lift of category O, and
there the translation functors have graded lifts (Stroppel 2003, §8).

**[literature]** arXiv:2106.12114, convention M⟨k⟩_d = M_{d−k}:
- θ^on Δ(0) ≅ Δ(λ) and θ^on Δ(s·0) ≅ Δ(λ)⟨−1⟩ (Theorem 4.5);
- θ^on is left adjoint to θ^out⟨−1⟩, and θ^out is left adjoint to θ^on⟨1⟩ (Theorem 4.3).

**[derived]** It follows that θ^on θ^out ≅ Id⟨−1⟩ ⊕ Id⟨1⟩ on the wall. Translated into the dissertation's convention
M⟨k⟩_n = M_{n+k}, the corrected rule `Comp` is exactly graded translation with two choices:
1. **Antidominant Vermas.** The antidominant Verma (discrete series side, t ≤ −2) is counted as the standard graded Verma
   shifted by ⟨1⟩.
2. **Out of the wall.** Translation out of the wall uses the lift θ̃ that is the right adjoint of θ^on. Its own right adjoint is
   θ^on⟨−2⟩: θ^on ⊣ θ̃ ⊣ θ^on⟨−2⟩ (dissertation convention), as in the dissertation's Ch. 6. No lift is a two-sided adjoint. With
   θ̃,
   θ^on θ^out = Id ⊕ Id⟨2⟩, which is the dissertation's formula.

The details are in `notes/gl2_reading.md`. One point is unverified: the paper indexes Vermas from the antidominant side (its
Remark 2.5), and I matched that indexing to "s·0 is antidominant" through θ^out P(λ) ≅ P(s·0).

## 3. The gl₂ reading

**[reading]** Lift the label t to a pair (a, b) with t = a − b − 1, and think of M(t) as v_a ⊗ v_b in V_∞ ⊗ V_∞. This is the
Bernstein–Frenkel–Khovanov / Frenkel–Khovanov–Stroppel picture. The extra datum a + b is the central character of 𝔤𝔩₂: one
passes from SL(2, ℝ) to GL(2, ℝ) and keeps track of the determinant twist. Then L(1) ⊗ – = V ⊗ – acts through the quantum
coproduct, and L(n) acts by Clebsch–Gordan for 𝔤𝔩₂:

  S_{n+1} = F S_n − D S_{n−1}, where D is the determinant.

**What is proved about this reading:**
- **[Lean]** `toComp_glF`: forgetting a + b turns the gl₂ step into `Comp.odot 1`, shifts included, once the normalizations of §2
  are made.
- **[Lean]** `gl_recursion`: for all n, the gl₂ recursion holds for the lifts of `Comp.odot`. So `Comp.odot` is gl₂'s L(n), and
  associativity (`Comp.monoidalAt`) says that L(n) ⊗ – acts through the representation ring.
- **[checked]** Without the two normalizations of §2 there is no match (search over the normalization family).

**Why sl₂ alone looked wrong at the wall.** On SL(2, ℝ) the label a + b is invisible, so the two strings that leave the wall
carry the same label. In gl₂ they are different vectors, v_{a+1} ⊗ v_a and v_a ⊗ v_{a+1}. This is why the sl_∞ test failed only
at the wall (`wall_obstruction`), and why E F = 1 + q² = q[2] there.

## 4. The chapter's literal algorithm

- **[Lean]** `HC_component_shift`: for every chapter input (start ≥ −1), the literal algorithm gives a vertex the shift of its
  component exactly when the vertex has weight ≤ −1, and no shift above. It is `Comp` cut off at the wall.
- **[Lean]** `HC_not_monoidalAt_relabel`: no relabelling of the shifts makes it associative, so it is not the graded
  translation for any normalization.
- **[checked]** No normalization in a search over 777 924 matches it.

**[reading]** In SL(2, ℝ) terms, a shift belongs to a module, the whole component. The wall cuts K-types, not modules. A
translated discrete series component that continues past −ρ keeps its shift on every vertex.

## 5. Summary

| Statement | Status |
| --- | --- |
| Strings = Vermas = one-sided (𝔤, K)-modules; blocks = infinitesimal characters | reading |
| Starts of L(n) ⊙ X = Clebsch–Gordan Verma flag | Lean (definitions; `example_L2`, `example_L3`) |
| `Comp.odot` associative | Lean (`Comp.monoidalAt`) |
| `Comp.odot` = gl₂ action through the coproduct, all n | Lean (`toComp_glF`, `gl_recursion`), given the two normalizations |
| The two normalizations = Stroppel's graded lifts, with signs | derived from arXiv:2106.12114, Theorems 4.3 and 4.5 |
| θ^on θ^out ≅ Id⟨−1⟩ ⊕ Id⟨1⟩, hence the dissertation's Id ⊕ Id⟨2⟩ | derived |
| Literal algorithm = `Comp` cut at the wall, never associative | Lean |
| Principal series | not covered |
