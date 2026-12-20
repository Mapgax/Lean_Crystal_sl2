# Translation functors on blocks: does the sl_∞ reading hold?

Lean: `CrystalSL2/SlInfty.lean`, namespace `CrystalSL2.Kashiwara`. Convention: B with start (m−1)ρ. Strings are labelled by their
start t, and the wall is t = −1.

## Setup

- **Vectors.** A vector in the Grothendieck group is a multiset of components (t, a), read as qᵃ[t]. Shifts ⟨a⟩ become powers of q.
- **Translation.** L(1) ⊙ – sends [t] to Tup[t] + Tdown[t], where Tup(t, a) = (t+1, a + 2·[t = −2]) and Tdown(t, a) = (t−1, a).
  This is the corrected rule, `Comp.odot 1`.
- **Blocks.** Block k ≥ 0 holds the two strings k and −2−k. The wall block −1 holds the one string −1.
- **Splitting.** `odot_one_split`: L(1) ⊙ X = Fb X + Eb X. Here Fb raises the block by one (`Fb_block`) and Eb lowers it by one
  (`Eb_block`).
- **Colours.** F_k := Fb on block k, and E_k := Eb on block k + 1.

All statements below are proved in Lean for every start and shift, not only for a range. As a cross-check I evaluated them in Lean
for starts −10…10, and an independent Python computation gives the same tables.

## The operators on small blocks

Columns: E_k F_k applied to [t], where k is the block of t; and F_{k−1} E_{k−1} applied to [t]. A dash means 0.

| t | block | E F [t] | F E [t] |
|---|---|---|---|
| 3 | 3 | [3] | [3] |
| 2 | 2 | [2] | [2] |
| 1 | 1 | [1] | [1] |
| 0 | 0 | [0] | **[0] + [−2]** |
| −1 | −1 (wall) | **(1 + q²)[−1]** | – |
| −2 | 0 | [−2] | **q²([0] + [−2])** |
| −3 | 1 | [−3] | [−3] |
| −4 | 2 | [−4] | [−4] |

## Relations

| relation | holds? | Lean |
|---|---|---|
| [E_k, F_l] = 0 for k ≠ l | yes, everywhere | follows from `Fb_block`, `Eb_block`: the two composites start and end in different blocks |
| F_k² = E_k² = 0, Serre relations | yes, everywhere | follows from the same two lemmas: F_k acts only on block k and moves it up |
| E_k F_k = 1 on block k, for k ≥ 0 | yes, also graded | `EF_away` |
| F_k E_k = 1 on block k+1, for k ≥ 0 | yes, also graded | `FE_away` |
| so [E_k, F_k] = h_k, which is +1 on block k and −1 on block k+1, for k ≥ 0 | yes, also graded | the two lemmas above |
| E₋₁ F₋₁ on the wall | **1 + q²**, not 1 | `EF_wall` |
| F₋₁ E₋₁ on block 0 | **rank one**: both strings go to their sum, not diagonal | `FE_wall` |
| [h₋₁, F₀] = F₀ | **fails** on q²[0] − [−2], for every rescaling | `wall_obstruction` |

**Adjointness.** In the basis [t], with the standard bilinear form, the transpose of Tup is Tdown, except at the one entry
Tup[−2] = q²[−1]. So the two operators are adjoint up to the shift ⟨2⟩, and only where a string crosses the wall (`Tdown_Tup`,
`Tup_Tdown`). This matches the statement that the two adjoints differ by ⟨2⟩.

## Verdict

1. **On strings (unfolded), the sl_∞ reading holds, with one q² at the wall.** Let f_t = Tup on [t] and e_t = Tdown on [t+1], for each
   t ∈ ℤ. Then e_t f_t = 1 and f_t e_t = 1 for every t ≠ −2. At t = −2 both are q² (`Tdown_Tup`, `Tup_Tdown`).
   - At q = 1 this is exactly the natural representation of sl_∞, with one colour per t.
   - Graded, the smallest repair is to give the one operator e₋₂ the shift ⟨−2⟩, that is, to use the other adjoint there. Then the
     relations hold exactly.
2. **On blocks (folded), which are the chapter's objects, sl_∞ holds for every colour k ≥ 0 and fails for the wall colour k = −1.**
   - The reason is `Fb_eq` and `Eb_eq`: the block operators are F_k = f_k + e_{−3−k} and E_k = e_k + f_{−3−k}.
   - These are the unfolded operators folded along the diagram involution k ↦ −3−k of A_∞. It swaps the two nodes −1 and −2 next to
     the wall and fixes none.
   - At the wall, folding produces E₋₁F₋₁ = 1 + q² = q[2]_q and a rank-one F₋₁E₋₁.
   - Dividing E₋₁ by 1 + q² makes E₋₁F₋₁ = 1 and F₋₁E₋₁ an idempotent, so the pair (E₋₁, F₋₁) alone becomes an sl₂ action over
     ℚ(q). But the full sl_∞ relations still fail, whatever scalars multiply E₋₁ and F₋₁ (`wall_obstruction`):
     - E₋₁ identifies q²[0] and [−2], while F₀ keeps them apart. So v = q²[0] − [−2] has E₋₁ v = 0, hence h₋₁ v = 0.
     - But F₀ v ≠ 0 and h₋₁ F₀ v = 0, so [h₋₁, F₀] = F₀ fails on v.
   - In sl_∞ terms: block 0 is not one weight space. Its two strings would need different weights for the wall colour.
3. **What the folded structure is.** Folding sl_∞ along a diagram involution and keeping generators of the form f + e is the shape of
   a quantum symmetric pair (an ıquantum group, of type AIII). To my knowledge this is the structure Bao and Wang found for
   translation functors in category O of type B. I cite this from memory; it is not checked in Lean. Testing the ıSerre relation at
   the wall would be the next step.

So for the chapter: the steps of an HC string between blocks k ≥ 0 behave exactly like sl_∞ crystal operators. The wall does not fit
sl_∞. It fits either after unfolding the blocks into strings (sl_∞ with one q²), or as a symmetric pair.
