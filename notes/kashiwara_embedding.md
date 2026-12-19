# Harish-Chandra strings as Kashiwara crystals

Lean: `CrystalSL2/KashiwaraEmbedding.lean`, namespace `CrystalSL2.Kashiwara`. TauCeti snapshot `main-2026-12-15` (`34fa879`).

## Verdict

**Not with the chapter's own weights.** In any `KashiwaraCrystal`, `f̃` lowers the weight by α = 2ρ and `ẽ` raises it by 2ρ. The
chapter's strings have vertices λ, λ + ρ, λ + 2ρ, …, one step ρ apart. So no crystal structure on such a string keeps these weights
(`no_rho_step`).

**Yes after re-weighting.** Keep the start and put vertex i at weight s − 2i (or s + 2i). Then the string is a Kashiwara crystal, and
L(n) acting on it gives the n + 1 strings of `Comp.odot`, with the same starts. Shifts are not part of a crystal: they stay extra data,
one number per component as in `Comp`.

## What TauCeti provides

Only two files exist in `TauCeti/RepresentationTheory/Crystal/Kashiwara/`:

| File | Declarations |
|---|---|
| `Basic.lean` | `KashiwaraCrystal D B`: `wt`, `e`, `f : ι → B → Option B`, `ε`, `φ : ι → B → WithBot ℤ`; axioms φ = ε + ⟨wt, h⟩, `f x = some y ↔ e y = some x`, `e` adds αᵢ and lowers ε by 1, `e = 0` where ε = −∞. Derived: shifts along `f`, `φ = −∞ ⇒ e = f = 0`, `ext` (determined by wt, e, ε), `transport` along a bijection, `ofWeight` (T_λ, ε = −∞), `elementary` (Bᵢ, indexed by ℤ) |
| `Tensor.lean` | `tensor` on `B₁ × B₂` with ε = max(ε₁, ε₂ − ⟨wt₁, h⟩), φ = max(φ₁ + ⟨wt₂, h⟩, φ₂), Kashiwara's rule (tie: `e` left, `f` right); `tensor_e_of_le`, `tensor_f_of_lt` and companions, `tensor_assoc`, `tensor_ofWeight_*` |

The structure needs a `CartanDatum`, not a `RootDatum`.

**Not in TauCeti:**
- no `Seminormal` predicate
- no morphisms of Kashiwara crystals, and no direct sums
- no B(∞), and no value ε = +∞ (`WithBot ℤ` has no top)
- no bridge from `NormalCrystal` (finite crystals over a `RootDatum`) to `KashiwaraCrystal`

So `L(n)` had to be built again (`Lk n`).

**Datum.** `D1 = CartanDatum.rankOne (2 • id) 1`: coweights ℤ, h = 1, weights Hom(ℤ, ℤ), α = 2. `w k` is the weight kρ, with ⟨w k, h⟩ = k
(`pairing_w`) and α = `w 2` (`root_eq`).

## The candidates

| Candidate | Lean | Result |
|---|---|---|
| (a) Verma or B(∞)-type: top b₀ of weight t; f̃ bₖ = bₖ₊₁ always; ε = k, φ = t − k | `verma t` | crystal; works with L(n) on the **left** |
| (b) dual: bottom b₀ of weight t; ẽ bₖ = bₖ₊₁ always; ε = −t − k, φ = k | `opp t` | crystal; works with L(n) on the **right** |
| (b) with L(n) on the left | `tensor_opp_f_last` | fails: infinitely many string ends |
| (c) ε = −∞ | – | impossible on a string: an element with ε = −∞ has ẽ = f̃ = 0 (TauCeti `ε_ne_bot_of_f_eq_some`) |
| the chapter's ε = +∞, steps of ρ | `no_rho_step` | not representable |

(b) is (a) with ẽ and f̃ swapped and the weights negated. It has the chapter's orientation: the string starts at the bottom and goes up
forever, the chapter's f̃ is Kashiwara's ẽ, and the chapter's Ψ = distance to the start is φ = k. The chapter's ε = ∞ becomes the finite
ε = −t − k.

The bent picture λ ↦ −λ − 2ρ is not used here. It matters only for shifts and blocks, which the crystal does not see.

## The exact bijections

A chapter string X with start s (vertices sρ, (s+1)ρ, … in the chapter, any shifts) goes to:

- (a) `verma s`: vertex i ↦ bᵢ, of weight (s − 2i)ρ. The start s is the highest weight.
- (b) `opp s`: vertex i ↦ bᵢ, of weight (s + 2i)ρ. The start s is the lowest weight.

Only the start keeps its weight. The other vertices are re-weighted: offset i becomes ∓2i, so the offsets are doubled, not halved.

**The tensor product, proved for all n and t.**
- `tensor_verma_eq`: `(Lk n).tensor (verma t)` is `vermaSum n t` transported along the explicit bijection `hook`. Here `vermaSum n t`
  is the disjoint union of the strings `verma (t + n − 2k)`, 0 ≤ k ≤ n. Equality holds for wt, ẽ and ε, so for the whole crystal.
- `hook (k, m)` = (m, k) if m ≤ n − k, and (n − k, 2k + m − n) otherwise. As for Clebsch–Gordan, f̃ first moves the L(n) factor, then the
  string.
- Ends: `tensor_verma_e_eq_none_iff` (tops are (0, k), k ≤ n), `tensor_verma_f_ne_none`, `tensor_verma_wt_top` (weight t + n − 2k).
- `tops_eq_odot`: the multiset {t + n − 2k} is `(Comp.odot n (t, a)).map Prod.fst`, for every shift a. Shifts do not change the crystal.
- With `opp t` on the left: `opp_tensor_f_eq_none_iff` (bottoms (k, n), k ≤ n), `opp_tensor_e_ne_none`, `opp_tensor_wt_bottom`
  (weight t − n + 2k), the same multiset.

These general proofs replace the planned `decide` checks for n ≤ 4. A numerical check (n ≤ 4, t from −8 to 7) agreed with them, including
the failure of (b) with L(n) on the left.

## Caveats

- The crystal does not see the wall −1, the blocks or the shifts. Everything new in the chapter (the shift rule, `Comp.monoidalAt`,
  `alpha_isCoherent`) stays extra data on the components.
- The direction of the factors matters: L(n) ⊙ X matches L(n) ⊗ (a) and (b) ⊗ L(n). This is Kashiwara's tensor rule, not a choice.
- The re-weighting means the chapter's f̃ (+ρ per step) is not a crystal operator for sl₂. It moves between blocks, like a translation
  functor. Its crystal meaning is that of the components, not of single vertices.
- `L(n)` here is a separate definition from `CrystalSL2.L`. Both have the same data, but no Lean bridge connects them.
