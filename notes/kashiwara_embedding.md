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

## The bridge to the finite crystals

Lean: `CrystalSL2/KashiwaraBridge.lean`.

- `ofNormal c` turns a finite sl₂-crystal (TauCeti's `NormalCrystal` over our root datum) into a `KashiwaraCrystal` over `D1`. It keeps
  the elements, ẽ and f̃, sends the weight a to aρ, and casts ε, φ from ℕ to `WithBot ℤ`. I built it for our rank-one datum only; TauCeti
  has no general converter from root data to Cartan data.
- `ofNormal_L`: `ofNormal (L n) = Lk n`. So `Lk n` is the old `L n`, nothing new.
- `ofNormal_tensor`: `ofNormal (c ⊗ d) = ofNormal c ⊗ ofNormal d`, for all finite crystals c and d. TauCeti's two tensor products agree.
  Both use the same tie rule: if φ(b₁) = ε(b₂), ẽ acts on the left factor and f̃ on the right one.
- `ofNormal_strictIso`: a strict isomorphism ψ : c ≅ d gives `ofNormal d = (ofNormal c).transport ψ`.
- `Lk_tensor_Lk`: Clebsch–Gordan carries over. `Lk n ⊗ Lk m` is the transport of the disjoint union of the `L(n + m − 2a)` along
  `cgMap`. The union stays an `ofNormal` of `NormalCrystal.sigma`, because TauCeti has no disjoint union of Kashiwara crystals.

## The +ρ step

**Short answer.** The chapter's f̃ (+ρ) is not a crystal operator. It is translation: an operation on whole strings, which a single vertex
cannot see. Owner's guess confirmed, with one refinement: "translation functor" here means L(1) ⊗ –, cut down to one summand.

**(A) No crystal operator steps by ρ.** `no_rho_step`: in any crystal over `D1`, ẽ and f̃ change the weight by 2ρ.

**(C) The chapter's vertices carry no string structure.** Take a chapter string X, put vertex i at weight (s + i)ρ, and put any crystal
structure on these vertices.
- `hc_f_eq_some`: every edge f̃ j = k has k = j − 2. So the crystal falls into the even and the odd vertices.
- `hc_not_string`: f̃ i is never i + 1, and neither is ẽ i.

**(B) What the step is instead: two levels.**

| level | objects | step | Lean |
|---|---|---|---|
| inside one string | the weight vectors bₖ of `verma t`, weight t − 2k | f̃, a step of α = 2ρ | `verma` |
| between strings | whole strings `verma s`, `verma (s + 1)`, …, one per chapter vertex | +ρ, translation | below |

- `verma_wt_ne_succ`: no map from `verma s` to `verma (s + 1)` keeps weights, since the weights have different parity. So the step is
  no morphism of crystals.
- `verma_tensor_rho`: `verma s ⊗ T_ρ = verma (s + 1)`, through bₖ ⊗ t_ρ ↦ bₖ. The step is a crystal operation on the whole string:
  tensor with the one-point crystal of weight ρ. That operation is a functor, not an operator on elements.
- `tensor_verma_eq` for n = 1: L(1) ⊗ `verma s` = `verma (s + 1)` ⊔ `verma (s − 1)`. Taking the upper summand is translation up, the
  lower one translation down. For modules: L(1) ⊗ M(s) has a Verma flag M(s + 1), M(s − 1), and the projection to a block picks one.
- On components (start, shift): `Tup (s, a) = (s + 1, a + 2·[s = −2])` and `Tdown (s, a) = (s − 1, a)`.
  - `odot_one_T`: L(1) ⊙ X = Tup X ⊔ Tdown X.
  - `Tup_iterate_fst`: Tup applied i times gives start s + i. The chapter's vertex i is the block reached after i steps up.
  - `odot_one_odot_one`: L(1) ⊙ L(1) ⊙ X = {Tup Tup X, Tdown Tup X, Tup Tdown X, Tdown Tdown X}.
  - `middle_away`: Tdown Tup X = X = Tup Tdown X if s ≠ −1, −2.
  - `middle_wall`: at s = −1 or −2 the two middle terms are X and X⟨2⟩. That is the shape Θ² = Θ ⊕ Θ⟨2⟩ of wall-crossing, matching
    `T₀⁻¹T₋₁⁰ = Id ⊕ Id⟨2⟩` in the docstring of `Comp.gain`. I have not compared it with the dissertation's definitions 6.3.1 and
    6.3.2.

**What is interpretation, not proof.** Reading the chapter's vertex i as "the Verma string `verma (s + i)`" is a reading, not a theorem.
Lean proves that this reading is consistent: the starts, the translation rule, the wall terms, and that the crystal sees each step as
⊗T_ρ. Lean has no category O, so "Tup is the translation functor θ" is proved only at the level of crystals and starts.

## Worked example: start −1 (at the wall), shift 0

X = (−1, 0), the chapter's HC₀,₀. As a Kashiwara crystal: `opp (−1)` (or `verma (−1)`), weights −1, −3, −5, … (Verma) or −1, 1, 3, …
(dual).

- **n = 1.** L(1) ⊙ X = {(0, 0), (−2, 0)} = Tup X ⊔ Tdown X. As crystals: L(1) ⊗ `verma (−1)` = `verma 0` ⊔ `verma (−2)`. No shift
  appears, because Tup adds ⟨2⟩ only when it leaves −2.
- **n = 2.** L(2) ⊙ X = {(1, 0), (−1, 2), (−3, 0)} (`example_L2`). As crystals: L(2) ⊗ `verma (−1)` = `verma 1` ⊔ `verma (−1)` ⊔
  `verma (−3)`. The crystal sees the three starts, not the ⟨2⟩.
- **Via L(1) twice.** L(1) ⊙ L(1) ⊙ X = {(1, 0), (−1, 0), (−1, 2), (−3, 0)} = (L(2) ⊙ X) ⊔ X: the middle pair is X ⊔ X⟨2⟩
  (`middle_wall`). This matches L(1) ⊗ L(1) = L(2) ⊕ L(0).
- **Hook bijection for n = 1.** `hook (k, m)` is (m, k) if m ≤ 1 − k, and otherwise (1 − k, 2k + m − 1):
  - string k = 0 (`verma 0`): b₀ ↦ (0, 0), b₁ ↦ (1, 0), b₂ ↦ (1, 1), …
  - string k = 1 (`verma (−2)`): b₀ ↦ (0, 1), b₁ ↦ (0, 2), …

## For a first reading: crystals for someone who knows HC modules and Clebsch–Gordan

**A crystal is the skeleton of a representation.** Take a finite-dimensional sl₂-module and a weight basis. Keep only:
- the basis vectors, as points;
- their weights;
- arrows f̃ : b ↦ b′, which say roughly "F sends b to a multiple of b′".

For L(n) the result is a chain of n + 1 points, of weights n, n − 2, …, −n. f̃ moves one step down the chain and lowers the weight by
α = 2 (in units of ρ). ε(b) counts the steps up to the top of the chain, φ(b) the steps down to the bottom.

**Tensor products have a combinatorial rule.** The points of L(n) ⊗ L(m) are pairs. A fixed rule, comparing φ of the left point with ε of
the right one, says which factor f̃ moves. Then the pairs fall into chains of lengths n + m + 1, n + m − 1, …. That is Clebsch–Gordan,
read off with no linear algebra. In Lean: `clebschGordan` and `Lk_tensor_Lk`.

**Infinite chains.** A Verma module M(t) has weights t, t − 2, t − 4, …, so its skeleton is a chain with a top and no bottom: `verma t`.
Kashiwara's axioms allow such chains. TauCeti's `KashiwaraCrystal` is exactly that setting. L(n) ⊗ M(t) has a Verma flag with
subquotients M(t + n), M(t + n − 2), …, M(t − n). Its crystal falls into exactly these chains (`tensor_verma_eq`), and the tops are
the chapter's starts (`tops_eq_odot`).

**Why the chapter's +ρ is a different kind of arrow.** A crystal arrow joins two vectors of one module, so it steps by α. The chapter's
arrow steps by ρ. No vector of M(s) has weight s + 1, so this arrow cannot join two vectors. It joins two modules, M(s) and M(s + 1). The
operation that does that is translation: tensor with L(1), then take one block. In crystal language this is the decomposition of
L(1) ⊗ `verma s` into `verma (s + 1)` ⊔ `verma (s − 1)`, keeping one piece. Equivalently, it is tensoring with the one-point crystal T_ρ.

So there are two levels:
- inside one chain, Kashiwara's f̃, step 2;
- between chains, translation, step 1.

The chapter's HC strings live on the second level. Each of their vertices is a whole Verma chain, and the formal shifts ⟨a⟩ are
bookkeeping for the second level. That is why the crystal cannot see them.

**The wall.** Away from the wall, up then down is the identity on objects. At the wall −1 it gives X ⊕ X⟨2⟩, the familiar shape of
wall-crossing, Θ² = Θ ⊕ Θ⟨2⟩. Lean checks this for every start and shift (`middle_wall`, `middle_away`).
