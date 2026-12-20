import CrystalSL2.KashiwaraBridge

/-!
# Translation functors on blocks: a test of the `sl_∞` reading

A vector is a multiset of components `(t, a)`, read as `q^a [t]` in the Grothendieck group: a
`ℕ[q]`-combination of strings. `L(1) ⊙ −` sends `[t]` to `Tup [t] + Tdown [t]`.

**Unfolded (strings).** `f_t = Tup` on `[t]`, `e_t = Tdown` on `[t + 1]`. Then `e_t f_t = 1` and
`f_t e_t = 1`, except at the wall crossing `t = -2`, where both are `q²` (`Tdown_Tup`, `Tup_Tdown`).
At `q = 1` this is the natural representation of `sl_∞`, one colour per `t ∈ ℤ`.

**Folded (blocks, the chapter's objects).** Block `k ≥ 0` holds the strings `k` and `-2 - k`, the
wall block `-1` the string `-1`. `L(1) ⊙ −` splits into the part `Fb` that raises the block by
one and the part `Eb` that lowers it (`odot_one_split`, `Fb_block`, `Eb_block`). `F_k`, `E_k`
are `Fb` on block `k` and `Eb` on block `k + 1`, so a composite of two of them is determined by its
source.
* `[E_k, F_l] = 0` for `k ≠ l`, `F_k² = E_k² = 0` and the Serre relations: block bookkeeping alone.
* `k ≥ 0`: `E_k F_k = 1` on block `k` (`EF_away`), `F_k E_k = 1` on block `k + 1` (`FE_away`).
  So `[E_k, F_k] = h_k`, `+1` on block `k` and `-1` on block `k + 1`: exactly `sl_∞`, also graded.
* `k = -1`: `E F = 1 + q²` on the wall (`EF_wall`), and `F E` on block `0` is not diagonal: it sends
  both strings to their sum (`FE_wall`). This is where the `sl_∞` reading fails.
-/

namespace CrystalSL2.Kashiwara

/-- The part of `L(1) ⊙ X` one block up. -/
def Fb (X : Comp) : Multiset Comp :=
  if 0 ≤ X.1 then {Tup X} else if X.1 = -1 then {Tup X} + {Tdown X} else {Tdown X}

/-- The part of `L(1) ⊙ X` one block down. -/
def Eb (X : Comp) : Multiset Comp :=
  if 0 ≤ X.1 then {Tdown X} else if X.1 = -1 then 0 else {Tup X}

/-- `L(1) ⊙ X = Fb X + Eb X`. -/
theorem odot_one_split (X : Comp) : Comp.odot 1 X = Fb X + Eb X := by
  rw [odot_one_T, Fb, Eb]
  split_ifs <;> simp [add_comm]

theorem Fb_block {X Y : Comp} (h : Y ∈ Fb X) : Comp.block Y.1 = Comp.block X.1 + 1 := by
  obtain ⟨t, a⟩ := X
  unfold Fb at h
  split_ifs at h with h1 h2
  · rw [Multiset.mem_singleton] at h; subst h; simp only [Tup, Comp.block]; split_ifs <;> omega
  · rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at h
    rcases h with h | h <;> subst h <;> simp only [Tup, Tdown, Comp.block] at * <;>
      split_ifs <;> omega
  · rw [Multiset.mem_singleton] at h; subst h; simp only [Tdown, Comp.block]; split_ifs <;> omega

theorem Eb_block {X Y : Comp} (h : Y ∈ Eb X) : Comp.block Y.1 + 1 = Comp.block X.1 := by
  obtain ⟨t, a⟩ := X
  unfold Eb at h
  split_ifs at h with h1 h2
  · rw [Multiset.mem_singleton] at h; subst h; simp only [Tdown, Comp.block]; split_ifs <;> omega
  · simp at h
  · rw [Multiset.mem_singleton] at h; subst h; simp only [Tup, Comp.block]; split_ifs <;> omega

/-- **The folded operators are sums of unfolded ones.** `Fb` is `f_t = Tup` on the strings
`t ≥ -1` plus `e = Tdown` on the strings `t ≤ -1`; on block `k` this is `F_k = f_k + e_{-3-k}`, with
the diagram involution `k ↦ -3 - k` of `A_∞` that swaps the two nodes `-1`, `-2` beside the wall. -/
theorem Fb_eq (X : Comp) :
    Fb X = (if -1 ≤ X.1 then {Tup X} else 0) + (if X.1 ≤ -1 then {Tdown X} else 0) := by
  unfold Fb
  split_ifs <;> first | omega | simp

/-- Likewise `E_k = e_k + f_{-3-k}`. -/
theorem Eb_eq (X : Comp) :
    Eb X = (if 0 ≤ X.1 then {Tdown X} else 0) + (if X.1 ≤ -2 then {Tup X} else 0) := by
  unfold Eb
  split_ifs <;> first | omega | simp

/-! ## The unfolded relations -/

theorem Tdown_Tup (s : ℤ) (a : ℕ) : Tdown (Tup (s, a)) = (s, a + if s = -2 then 2 else 0) := by
  simp [Tup, Tdown]

theorem Tup_Tdown (s : ℤ) (a : ℕ) : Tup (Tdown (s, a)) = (s, a + if s = -1 then 2 else 0) := by
  simp only [Tup, Tdown, sub_add_cancel, Prod.mk.injEq, true_and]
  congr 1
  simp only [sub_eq_iff_eq_add]
  norm_num

/-! ## The folded relations -/

/-- `E_k F_k = 1` on block `k ≥ 0`. -/
theorem EF_away (X : Comp) (h : 0 ≤ Comp.block X.1) : (Fb X).bind Eb = {X} := by
  obtain ⟨t, a⟩ := X
  simp only [Comp.block] at h
  by_cases h0 : 0 ≤ t
  · simp [Fb, Eb, h0, Tup, Tdown, show (0 : ℤ) ≤ t + 1 by omega, show t ≠ -2 by omega]
  · have : t ≠ -1 := by split_ifs at h <;> omega
    simp [Fb, Eb, h0, this, Tup, Tdown, show t - 1 ≠ -1 by omega, show t - 1 ≠ -2 by omega,
      show ¬ (1 : ℤ) ≤ t by omega]

/-- `F_k E_k = 1` on block `k + 1`, `k ≥ 0`. -/
theorem FE_away (X : Comp) (h : 1 ≤ Comp.block X.1) : (Eb X).bind Fb = {X} := by
  obtain ⟨t, a⟩ := X
  simp only [Comp.block] at h
  by_cases h0 : 0 ≤ t
  · simp [Fb, Eb, h0, Tup, Tdown, show (1 : ℤ) ≤ t by split_ifs at h <;> omega,
      show t - 1 ≠ -2 by omega]
  · have h1 : t ≠ -1 := by split_ifs at h <;> omega
    have h2 : t ≠ -2 := by split_ifs at h <;> omega
    simp [Fb, Eb, h0, h1, h2, Tup, Tdown, show ¬ 0 ≤ t + 1 by split_ifs at h <;> omega,
      show t + 1 ≠ -1 by omega]

/-- **At the wall** `E₋₁ F₋₁ = 1 + q²`. -/
theorem EF_wall (a : ℕ) : (Fb (-1, a)).bind Eb = {(-1, a)} + {(-1, a + 2)} := by
  simp [Fb, Eb, Tup, Tdown]

/-- **On block `0`**, `F₋₁ E₋₁` sends each of the two strings `0`, `-2` to their sum (with the
shift `⟨2⟩` from `-2`): a rank-one map, not `-h` of anything diagonal. -/
theorem FE_wall (a : ℕ) :
    (Eb (0, a)).bind Fb = {(0, a)} + {(-2, a)} ∧
      (Eb (-2, a)).bind Fb = {(0, a + 2)} + {(-2, a + 2)} := by
  constructor <;> simp [Fb, Eb, Tup, Tdown]

/-- **No rescaling repairs the wall.** `E₋₁` identifies `q²[0]` and `[-2]`, but `F₀` keeps them
apart. So `v = q²[0] - [-2]` has `E₋₁ v = 0`, hence `h₋₁ v = 0` (`F₋₁` vanishes on block `0`),
while `h₋₁ F₀ v = 0` and `F₀ v ≠ 0`: the relation `[h₋₁, F₀] = F₀` fails on `v`, whatever scalars
multiply `E₋₁` and `F₋₁`. -/
theorem wall_obstruction (a : ℕ) :
    Eb (0, a + 2) = Eb (-2, a) ∧ Fb (0, a + 2) = {(1, a + 2)} ∧ Fb (-2, a) = {(-3, a)} := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fb, Eb, Tup, Tdown]

end CrystalSL2.Kashiwara
