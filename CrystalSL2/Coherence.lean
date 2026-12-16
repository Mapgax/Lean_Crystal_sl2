import CrystalSL2.HarishChandra

/-!
# A coherent associativity for `⊙`

The action of finite crystals on components, `Comp.odot`, is associative up to a bijection of
components (`Comp.monoidalAt`). This file chooses these bijections explicitly and shows that the
choice is coherent: it satisfies the pentagon and the unit laws (`alpha_isCoherent`).

* `Odot n X` is `L(n) ⊙ X` as a family indexed by the elements of `L(n)`.
* `cg n m` is the Clebsch–Gordan bijection for all `n` and `m`, an isomorphism of crystals by
  `cgCrystalIso`.
* `alpha n m s` is the associativity `(L(n) ⊗ L(m)) ⊙ X ≃ L(n) ⊙ (L(m) ⊙ X)` for `X` with start `s`.

**The rule.** An element `(i, j)` on the right is a path `s → u → t` of starts, with
`u = s + m - 2j`. Fix `s` and `t`, and order the possible `u` by their distance `|u + 1|` from the
wall, the lower one first if two are equally far. Then `alpha` sends the component `L(n + m - 2a)` to the `a`-th `u`,
counted from `0`. The number `rk n m s i j` is this position.

The exact statement and its limits are discussed in `notes/coherence.md`.
-/

namespace CrystalSL2

open TauCeti

namespace Coherence

/-! ## The rank of a path and the Clebsch–Gordan hook, on numbers -/

/-- The position of `u = s + m - 2j` among the intermediate starts with the same end, ordered by the
distance from the wall, the lower one first. -/
def rk (n m : ℕ) (s : ℤ) (i j : ℕ) : ℕ :=
  if s + m - 2 * j ≤ -1 then (j - max (max 0 ((i : ℤ) + j - n)) (s + m + 2 - j)).toNat
  else (min (min (m : ℤ) (i + j)) (s + m + 1 - j) - j).toNat

/-- Step `k` of the string `a` in `L(n) ⊗ L(m)`; compare `cgMap`. -/
def cgN (n a k : ℕ) : ℕ × ℕ := if k ≤ n - a then (k, a) else (n - a, k + 2 * a - n)

/-- The possible values of `r = rk n m s i j` if `u ≤ -1`. -/
def RkNeg (r n m s i j : ℤ) : Prop :=
  (r = j ∧ i + j ≤ n ∧ s + m + 2 ≤ j) ∨ (r = n - i ∧ n ≤ i + j ∧ s + m + 2 + n ≤ i + 2 * j) ∨
  (r = 2 * j - s - m - 2 ∧ j ≤ s + m + 2 ∧ i + 2 * j ≤ s + m + 2 + n ∧ s + m + 2 ≤ 2 * j) ∨
  (r = 0 ∧ 2 * j = s + m + 1)

/-- The possible values of `r = rk n m s i j` if `0 ≤ u`. -/
def RkPos (r m s i j : ℤ) : Prop :=
  (r = m - j ∧ m ≤ i + j ∧ j ≤ s + 1) ∨ (r = i ∧ i + j ≤ m ∧ i + 2 * j ≤ s + m + 1) ∨
  (r = s + m + 1 - 2 * j ∧ s + 1 ≤ j ∧ s + m + 1 ≤ i + 2 * j)

/-- `(x, y)` is step `k` of the string `a`, whose left factor is `L(n)`. -/
def Hook (n a k x y : ℤ) : Prop :=
  (k ≤ n - a ∧ x = k ∧ y = a) ∨ (n - a < k ∧ x = n - a ∧ y = k + 2 * a - n)

theorem rk_neg {n m : ℕ} {s : ℤ} {i j : ℕ} (h : s + m - 2 * j ≤ -1) (hi : i ≤ n) :
    RkNeg (rk n m s i j) n m s i j := by
  unfold RkNeg rk; rw [ite_eq_left h]; omega

theorem rk_pos {n m : ℕ} {s : ℤ} {i j : ℕ} (h : 0 ≤ s + m - 2 * j) (hj : j ≤ m) :
    RkPos (rk n m s i j) m s i j := by
  unfold RkPos rk; rw [ite_eq_right (by omega)]; omega

theorem hook_cgN {n a : ℕ} (ha : a ≤ n) (k : ℕ) :
    Hook n a k (cgN n a k).1 (cgN n a k).2 := by
  unfold Hook cgN; split_ifs <;> dsimp only <;> omega

/-- `a = rk` is the label of a component of `L(n) ⊗ L(m)` that has the weight of `(i, j)`. -/
theorem rk_le {n m : ℕ} {s : ℤ} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) :
    rk n m s i j ≤ n ∧ rk n m s i j ≤ m ∧ rk n m s i j ≤ i + j ∧ i + j + rk n m s i j ≤ n + m := by
  rcases le_or_gt (s + m - 2 * j) (-1) with h | h
  · rcases rk_neg (n := n) (s := s) (i := i) h hi with h | h | h | h <;> omega
  · rcases rk_pos (n := n) (s := s) (i := i) (by omega) hj with h | h | h <;> omega

/-- On a weight space, `rk` is injective. -/
theorem rk_inj {n m : ℕ} {s : ℤ} {i j i' j' : ℕ} (hi : i ≤ n) (hj : j ≤ m) (hi' : i' ≤ n)
    (hj' : j' ≤ m) (h : i + j = i' + j') (hr : rk n m s i j = rk n m s i' j') : j = j' := by
  rcases le_or_gt (s + m - 2 * j) (-1) with h1 | h1 <;>
  rcases le_or_gt (s + m - 2 * j') (-1) with h2 | h2
  · rcases rk_neg (n := n) (s := s) (i := i) h1 hi with a | a | a | a <;>
    rcases rk_neg (n := n) (s := s) (i := i') h2 hi' with b | b | b | b <;> omega
  · rcases rk_neg (n := n) (s := s) (i := i) h1 hi with a | a | a | a <;>
    rcases rk_pos (n := n) (s := s) (i := i') (by omega) hj' with b | b | b <;> omega
  · rcases rk_pos (n := n) (s := s) (i := i) (by omega) hj with a | a | a <;>
    rcases rk_neg (n := n) (s := s) (i := i') h2 hi' with b | b | b | b <;> omega
  · rcases rk_pos (n := n) (s := s) (i := i) (by omega) hj with a | a | a <;>
    rcases rk_pos (n := n) (s := s) (i := i') (by omega) hj' with b | b | b <;> omega

/-- The distance of a start from the wall. -/
def dist (t : ℤ) : ℤ := Comp.block t + 1

theorem dist_cases (t : ℤ) : (-1 ≤ t ∧ dist t = t + 1) ∨ (t ≤ -2 ∧ dist t = -t - 1) := by
  unfold dist Comp.block; split_ifs <;> omega

/-- The gain in terms of the distances from the wall. -/
theorem gain_cases (n : ℕ) (s t : ℤ) :
    (dist s + dist t ≤ n ∧ -1 ≤ s ∧ (Comp.gain n s t : ℤ) = n - dist s - dist t) ∨
    (dist s + dist t ≤ n ∧ s ≤ -2 ∧ (Comp.gain n s t : ℤ) = n - dist s - dist t + 2) ∨
    (n < dist s + dist t ∧ (Comp.gain n s t : ℤ) = 0) := by
  unfold dist Comp.gain; split_ifs <;> omega

private theorem arith_pos {n m i j a s S T U A B C : ℤ} (hj0 : 0 ≤ j) (hi : i ≤ n)
    (hU : U = s + m - 2 * j + 1)
    (hS : (-1 ≤ s ∧ S = s + 1) ∨ (s ≤ -2 ∧ S = -s - 1))
    (hT : (-1 ≤ s + n + m - 2 * (i + j) ∧ T = s + n + m - 2 * (i + j) + 1) ∨
      (s + n + m - 2 * (i + j) ≤ -2 ∧ T = -(s + n + m - 2 * (i + j)) - 1))
    (hA : (S + T ≤ n + m - 2 * a ∧ -1 ≤ s ∧ A = n + m - 2 * a - S - T) ∨
      (S + T ≤ n + m - 2 * a ∧ s ≤ -2 ∧ A = n + m - 2 * a - S - T + 2) ∨
      (n + m - 2 * a < S + T ∧ A = 0))
    (hB : (S + U ≤ m ∧ -1 ≤ s ∧ B = m - S - U) ∨ (S + U ≤ m ∧ s ≤ -2 ∧ B = m - S - U + 2) ∨
      (m < S + U ∧ B = 0))
    (hC : (U + T ≤ n ∧ C = n - U - T) ∨ (n < U + T ∧ C = 0))
    (h : (a = m - j ∧ m ≤ i + j ∧ j ≤ s + 1) ∨ (a = i ∧ i + j ≤ m ∧ i + 2 * j ≤ s + m + 1) ∨
      (a = s + m + 1 - 2 * j ∧ s + 1 ≤ j ∧ s + m + 1 ≤ i + 2 * j)) : A = B + C := by
  subst hU
  rcases h with h | h | h <;> rcases hS with hS | hS <;> rcases hT with hT | hT <;>
    rcases hB with hB | hB | hB <;> rcases hC with hC | hC <;> omega

private theorem arith_neg {n m i j a s S T U A B C d : ℤ} (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i ≤ n)
    (hj : j ≤ m) (hu : (s + m - 2 * j = -1 ∧ U = 0 ∧ d = 0) ∨
      (s + m - 2 * j ≤ -2 ∧ U = -(s + m - 2 * j) - 1 ∧ d = 2))
    (hS : (-1 ≤ s ∧ S = s + 1) ∨ (s ≤ -2 ∧ S = -s - 1))
    (hT : (-1 ≤ s + n + m - 2 * (i + j) ∧ T = s + n + m - 2 * (i + j) + 1) ∨
      (s + n + m - 2 * (i + j) ≤ -2 ∧ T = -(s + n + m - 2 * (i + j)) - 1))
    (hA : (S + T ≤ n + m - 2 * a ∧ -1 ≤ s ∧ A = n + m - 2 * a - S - T) ∨
      (S + T ≤ n + m - 2 * a ∧ s ≤ -2 ∧ A = n + m - 2 * a - S - T + 2) ∨
      (n + m - 2 * a < S + T ∧ A = 0))
    (hB : (S + U ≤ m ∧ -1 ≤ s ∧ B = m - S - U) ∨ (S + U ≤ m ∧ s ≤ -2 ∧ B = m - S - U + 2) ∨
      (m < S + U ∧ B = 0))
    (hC : (U + T ≤ n ∧ C = n - U - T + d) ∨ (n < U + T ∧ C = 0))
    (h : (a = j ∧ i + j ≤ n ∧ s + m + 2 ≤ j) ∨ (a = n - i ∧ n ≤ i + j ∧ s + m + 2 + n ≤ i + 2 * j) ∨
      (a = 2 * j - s - m - 2 ∧ j ≤ s + m + 2 ∧ i + 2 * j ≤ s + m + 2 + n ∧ s + m + 2 ≤ 2 * j) ∨
      (a = 0 ∧ 2 * j = s + m + 1)) : A = B + C := by
  rcases h with h | h | h | h <;> rcases hu with hu | hu <;> rcases hS with hS | hS <;>
    rcases hT with hT | hT <;> rcases hB with hB | hB | hB <;> rcases hC with hC | hC <;> omega

/-- Component `a = rk` on the left has the same shift as `(i, j)` on the right. -/
theorem gain_rk {n m : ℕ} {s : ℤ} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) :
    Comp.gain (n + m - 2 * rk n m s i j) s (s + n + m - 2 * (i + j)) =
      Comp.gain m s (s + m - 2 * j) +
        Comp.gain n (s + m - 2 * j) (s + n + m - 2 * (i + j)) := by
  have hb := rk_le (s := s) hi hj
  have hc : ((n + m - 2 * rk n m s i j : ℕ) : ℤ) = n + m - 2 * rk n m s i j := by omega
  have hA := gain_cases (n + m - 2 * rk n m s i j) s (s + n + m - 2 * (i + j))
  rw [hc] at hA
  have hB := gain_cases m s (s + m - 2 * j)
  have hC := gain_cases n (s + m - 2 * j) (s + n + m - 2 * (i + j))
  have hi' : (i : ℤ) ≤ n := by exact_mod_cast hi
  have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
  have hU := dist_cases (s + m - 2 * j)
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_natCast, Nat.cast_add]
  rcases le_or_gt (s + m - 2 * j) (-1) with h | h
  · refine arith_neg (d := if s + m - 2 * j = -1 then 0 else 2) (Int.natCast_nonneg i)
      (Int.natCast_nonneg j) hi' hj' ?_ (dist_cases s) (dist_cases _) hA hB ?_ (rk_neg h hi)
    · clear hA hB hC hb; split_ifs <;> omega
    · clear hA hB hb; split_ifs <;> omega
  · refine arith_pos (Int.natCast_nonneg j) hi' ?_ (dist_cases s) (dist_cases _) hA hB ?_
      (rk_pos (by omega) hj)
    · clear hA hB hC hb; omega
    · clear hA hB hb; omega

/-! ## The pentagon on numbers

In the first letter of the names, `n` means that the start after `L(p)` is at or below the wall, and
`p` that it is above; the second letter is the same for the start after `L(m)`. -/

set_option maxHeartbeats 0 in
-- The case split has a few hundred branches, each closed by `omega`.
private theorem pentagon_nn {n m p s e f g a b c c' k' g' e₁ f₁ e₂ j' f₂ g₂ : ℤ}
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (he : e ≤ n) (hf : f ≤ m) (hg : g ≤ p)
    (hu : s + p - 2 * g ≤ -1) (hv : s + p - 2 * g + m - 2 * f ≤ -1)
    (ha : RkNeg a n m (s + p - 2 * g) e f) (hc : RkNeg c (n + m - 2 * a) p s (e + f - a) g)
    (hb : RkNeg b m p s f g) (hc' : RkNeg c' n (m + p - 2 * b) s e (f + g - b))
    (h1 : Hook (n + m - 2 * a) c (e + f - a + g - c) k' g') (h2 : Hook n a k' e₁ f₁)
    (h3 : Hook n c' (e + (f + g - b) - c') e₂ j') (h4 : Hook m b j' f₂ g₂) :
    e₁ = e₂ ∧ f₁ = f₂ ∧ g' = g₂ := by
  unfold RkNeg at *
  unfold Hook at *
  rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
    rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
    try (exfalso; clear hc hc' h1 h2 h3 h4; omega)
  all_goals rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;>
    try (exfalso; clear hc' h1 h2 h3 h4; omega)
  all_goals rcases hc' with ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ <;>
    try (exfalso; clear h1 h2 h3 h4; omega)
  all_goals rcases h1 with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;>
    try (exfalso; clear h2 h3 h4; omega)
  all_goals rcases h3 with ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩ <;>
    try (exfalso; clear h2 h4; omega)
  all_goals rcases h2 with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩ <;>
    try (exfalso; clear h4; omega)
  all_goals rcases h4 with ⟨h4, rfl, rfl⟩ | ⟨h4, rfl, rfl⟩ <;> omega

set_option maxHeartbeats 0 in
-- The case split has a few hundred branches, each closed by `omega`.
private theorem pentagon_np {n m p s e f g a b c c' k' g' e₁ f₁ e₂ j' f₂ g₂ : ℤ}
    (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (he : e ≤ n) (hg : g ≤ p)
    (hu : s + p - 2 * g ≤ -1) (hv : 0 ≤ s + p - 2 * g + m - 2 * f)
    (ha : RkPos a m (s + p - 2 * g) e f) (hc : RkNeg c (n + m - 2 * a) p s (e + f - a) g)
    (hb : RkNeg b m p s f g) (hc' : RkPos c' (m + p - 2 * b) s e (f + g - b))
    (h1 : Hook (n + m - 2 * a) c (e + f - a + g - c) k' g') (h2 : Hook n a k' e₁ f₁)
    (h3 : Hook n c' (e + (f + g - b) - c') e₂ j') (h4 : Hook m b j' f₂ g₂) :
    e₁ = e₂ ∧ f₁ = f₂ ∧ g' = g₂ := by
  unfold RkNeg RkPos at *
  unfold Hook at *
  rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
    rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
    try (exfalso; clear hc hc' h1 h2 h3 h4; omega)
  all_goals rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;>
    try (exfalso; clear hc' h1 h2 h3 h4; omega)
  all_goals rcases hc' with ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ <;>
    try (exfalso; clear h1 h2 h3 h4; omega)
  all_goals rcases h1 with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;>
    try (exfalso; clear h2 h3 h4; omega)
  all_goals rcases h3 with ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩ <;>
    try (exfalso; clear h2 h4; omega)
  all_goals rcases h2 with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩ <;>
    try (exfalso; clear h4; omega)
  all_goals rcases h4 with ⟨h4, rfl, rfl⟩ | ⟨h4, rfl, rfl⟩ <;> omega

set_option maxHeartbeats 0 in
-- The case split has a few hundred branches, each closed by `omega`.
private theorem pentagon_pn {n m p s e f g a b c c' k' g' e₁ f₁ e₂ j' f₂ g₂ : ℤ}
    (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (he : e ≤ n) (hf : f ≤ m)
    (hu : 0 ≤ s + p - 2 * g) (hv : s + p - 2 * g + m - 2 * f ≤ -1)
    (ha : RkNeg a n m (s + p - 2 * g) e f) (hc : RkPos c p s (e + f - a) g)
    (hb : RkPos b p s f g) (hc' : RkNeg c' n (m + p - 2 * b) s e (f + g - b))
    (h1 : Hook (n + m - 2 * a) c (e + f - a + g - c) k' g') (h2 : Hook n a k' e₁ f₁)
    (h3 : Hook n c' (e + (f + g - b) - c') e₂ j') (h4 : Hook m b j' f₂ g₂) :
    e₁ = e₂ ∧ f₁ = f₂ ∧ g' = g₂ := by
  unfold RkNeg RkPos at *
  unfold Hook at *
  rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
    rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
    try (exfalso; clear hc hc' h1 h2 h3 h4; omega)
  all_goals rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  all_goals rcases hc' with ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ <;>
    try (exfalso; clear h1 h2 h3 h4; omega)
  all_goals rcases h1 with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
  all_goals rcases h3 with ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩ <;>
    try (exfalso; clear h2 h4; omega)
  all_goals rcases h2 with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩ <;>
    try (exfalso; clear h4; omega)
  all_goals rcases h4 with ⟨h4, rfl, rfl⟩ | ⟨h4, rfl, rfl⟩ <;> omega

set_option maxHeartbeats 0 in
-- The case split has a few hundred branches, each closed by `omega`.
private theorem pentagon_pp {n m p s e f g a b c c' k' g' e₁ f₁ e₂ j' f₂ g₂ : ℤ}
    (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (he : e ≤ n) (hf : f ≤ m)
    (hv : 0 ≤ s + p - 2 * g + m - 2 * f)
    (ha : RkPos a m (s + p - 2 * g) e f) (hc : RkPos c p s (e + f - a) g)
    (hb : RkPos b p s f g) (hc' : RkPos c' (m + p - 2 * b) s e (f + g - b))
    (h1 : Hook (n + m - 2 * a) c (e + f - a + g - c) k' g') (h2 : Hook n a k' e₁ f₁)
    (h3 : Hook n c' (e + (f + g - b) - c') e₂ j') (h4 : Hook m b j' f₂ g₂) :
    e₁ = e₂ ∧ f₁ = f₂ ∧ g' = g₂ := by
  unfold RkPos at *
  unfold Hook at *
  rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
    rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  all_goals rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  all_goals rcases hc' with ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩
  all_goals rcases h1 with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
  all_goals rcases h3 with ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩ <;>
    try (exfalso; clear h2 h4; omega)
  all_goals rcases h2 with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩ <;>
    try (exfalso; clear h4; omega)
  all_goals rcases h4 with ⟨h4, rfl, rfl⟩ | ⟨h4, rfl, rfl⟩ <;> omega

/-! ## The indexed action -/

end Coherence

open Coherence

/-- `L(n) ⊙ X` as a family of components, indexed by the elements of `L(n)`. -/
def Odot (n : ℕ) (X : Comp) (k : Fin (n + 1)) : Comp :=
  (X.1 + n - 2 * k, X.2 + Comp.gain n X.1 (X.1 + n - 2 * k))

/-- Forgetting the index gives back `Comp.odot`. -/
theorem map_Odot (n : ℕ) (X : Comp) :
    (Finset.univ : Finset (Fin (n + 1))).val.map (Odot n X) = Comp.odot n X := by
  have h : Multiset.range (n + 1) = (Finset.univ : Finset (Fin (n + 1))).val.map Fin.val := by
    rw [← Finset.range_val, ← Fin.map_valEmbedding_univ.trans (Nat.Iio_eq_range (n + 1))]; rfl
  rw [Comp.odot, h, Multiset.map_map]; rfl

/-- The elements of `⨁ₐ L(n + m - 2a)`, the Clebsch–Gordan decomposition of `L(n) ⊗ L(m)`. -/
abbrev Strings (n m : ℕ) := Σ a : Fin (min n m + 1), Fin (n + m - 2 * a + 1)

/-- The components of `(L(n) ⊗ L(m)) ⊙ X`. -/
def leftFamily (n m : ℕ) (X : Comp) (x : Strings n m) : Comp := Odot (n + m - 2 * x.1) X x.2

/-- The components of `L(n) ⊙ (L(m) ⊙ X)`. -/
def rightFamily (n m : ℕ) (X : Comp) (y : Fin (n + 1) × Fin (m + 1)) : Comp :=
  Odot n (Odot m X y.2) y.1

/-! ## Clebsch–Gordan for all `n` and `m` -/

/-- `cgMap` without the assumption `m ≤ n`. -/
def cgFun (n m : ℕ) (x : Strings n m) : Fin (n + 1) × Fin (m + 1) :=
  (⟨(cgN n x.1 x.2).1, by
      have h1 := x.1.2; have h2 := x.2.2; unfold cgN; split_ifs <;> dsimp only <;> omega⟩,
    ⟨(cgN n x.1 x.2).2, by
      have h1 := x.1.2; have h2 := x.2.2; unfold cgN; split_ifs <;> dsimp only <;> omega⟩)

theorem cgFun_bijective (n m : ℕ) : Function.Bijective (cgFun n m) := by
  constructor
  · rintro ⟨a, k⟩ ⟨a', k'⟩ hx
    have h1 := a.2; have h2 := a'.2; have h3 := k.2; have h4 := k'.2
    have key : a.val = a'.val ∧ k.val = k'.val := by
      simp only [cgFun, cgN, Prod.mk.injEq, Fin.mk.injEq] at hx
      split_ifs at hx <;> dsimp only at hx <;> omega
    obtain ⟨ha, hk⟩ := key
    obtain rfl := Fin.ext ha
    obtain rfl := Fin.ext hk
    rfl
  · rintro ⟨i, j⟩
    have h1 := i.2; have h2 := j.2
    by_cases hij : i.val + j.val ≤ n
    · refine ⟨⟨⟨j, by omega⟩, ⟨i, by dsimp only; omega⟩⟩, ?_⟩
      simp only [cgFun, cgN, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> dsimp only <;> omega
    · refine ⟨⟨⟨n - i, by omega⟩, ⟨j + 2 * i - n, by dsimp only; omega⟩⟩, ?_⟩
      simp only [cgFun, cgN, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> dsimp only <;> omega

/-- The Clebsch–Gordan bijection `⨁ₐ L(n + m - 2a) ≃ L(n) ⊗ L(m)`. -/
noncomputable def cg (n m : ℕ) : Strings n m ≃ Fin (n + 1) × Fin (m + 1) :=
  Equiv.ofBijective (cgFun n m) (cgFun_bijective n m)

theorem cg_apply (n m : ℕ) (x : Strings n m) : cg n m x = cgFun n m x := rfl

private theorem cgFun_of_le {n m : ℕ} {a : Fin (min n m + 1)} {k : Fin (n + m - 2 * a + 1)}
    (hk : k.val ≤ n - a) :
    cgFun n m ⟨a, k⟩ = (⟨k, by have := a.2; omega⟩, ⟨a, by have := a.2; omega⟩) := by
  simp only [cgFun, cgN, ite_eq_left hk]

private theorem cgFun_of_lt {n m : ℕ} {a : Fin (min n m + 1)} {k : Fin (n + m - 2 * a + 1)}
    (hk : ¬ k.val ≤ n - a) :
    cgFun n m ⟨a, k⟩ = (⟨n - a, by omega⟩,
      ⟨k + 2 * a - n, by have := a.2; have := k.2; omega⟩) := by
  simp only [cgFun, cgN, ite_eq_right hk]

/-- `cg` is a strict isomorphism of crystals, for all `n` and `m`; compare `cgIso`. -/
noncomputable def cgCrystalIso (n m : ℕ) :
    NormalCrystal.StrictIso
      (NormalCrystal.sigma fun a : Fin (min n m + 1) => L (n + m - 2 * a))
      ((L n).tensor (L m)) where
  toEquiv := cg n m
  wt_toFun := by
    rintro ⟨a, k⟩
    have h1 := a.2; have h3 := k.2
    change ((L n).tensor (L m)).wt (cgFun n m ⟨a, k⟩) = (L (n + m - 2 * a)).wt k
    by_cases hk : k.val ≤ n - a
    · rw [cgFun_of_le hk, rule_wt]; funext; simp only [L, Pi.add_apply]; omega
    · rw [cgFun_of_lt hk, rule_wt]; funext; simp only [L, Pi.add_apply]; omega
  e_toFun := by
    rintro i ⟨a, k⟩
    rw [eq_α i]
    have h1 := a.2; have h3 := k.2
    change ((L n).tensor (L m)).e α (cgFun n m ⟨a, k⟩) =
      (((L (n + m - 2 * a)).e α k).map (Sigma.mk a)).map (cgFun n m)
    by_cases hk : k.val ≤ n - a
    · rw [cgFun_of_le hk, rule_e, ite_eq_left (by simp only [L]; omega)]
      by_cases h0 : 0 < k.val
      · rw [L_e_of_pos (n + m - 2 * a) k h0, L_e_of_pos n ⟨k, _⟩ h0]
        simp only [Option.map_some, Option.some.injEq]
        rw [cgFun_of_le (by dsimp only; omega)]
      · rw [L_e_of_zero (n + m - 2 * a) k (by omega), L_e_of_zero n ⟨k, _⟩ (by dsimp only; omega)]
        rfl
    · rw [cgFun_of_lt hk, rule_e, ite_eq_right (by simp only [L]; omega)]
      rw [L_e_of_pos (n + m - 2 * a) k (by omega),
        L_e_of_pos m ⟨k + 2 * a - n, _⟩ (by dsimp only; omega)]
      simp only [Option.map_some, Option.some.injEq]
      by_cases h5 : k.val - 1 ≤ n - a
      · rw [cgFun_of_le h5]; simp only [Prod.mk.injEq, Fin.ext_iff]; omega
      · rw [cgFun_of_lt h5]; simp only [Prod.mk.injEq, Fin.ext_iff]; exact ⟨trivial, by omega⟩

/-! ## The associativity -/

/-- The inverse of `alpha`: `(i, j)` lies in the component with label `rk`, at the place given by
its weight. -/
def alphaInvFun (n m : ℕ) (s : ℤ) (y : Fin (n + 1) × Fin (m + 1)) : Strings n m :=
  ⟨⟨rk n m s y.1 y.2, by
      have h := rk_le (s := s) (Nat.le_of_lt_succ y.1.2) (Nat.le_of_lt_succ y.2.2); omega⟩,
    ⟨y.1 + y.2 - rk n m s y.1 y.2, by
      have h := rk_le (s := s) (Nat.le_of_lt_succ y.1.2) (Nat.le_of_lt_succ y.2.2)
      dsimp only; omega⟩⟩

theorem alphaInvFun_injective (n m : ℕ) (s : ℤ) : Function.Injective (alphaInvFun n m s) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hi := Nat.le_of_lt_succ i.2; have hj := Nat.le_of_lt_succ j.2
  have hi' := Nat.le_of_lt_succ i'.2; have hj' := Nat.le_of_lt_succ j'.2
  have h1 : rk n m s i j = rk n m s i' j' := congrArg (fun x : Strings n m => x.1.val) h
  have h2 : i.val + j.val - rk n m s i j = i'.val + j'.val - rk n m s i' j' :=
    congrArg (fun x : Strings n m => x.2.val) h
  have b1 := rk_le (s := s) hi hj; have b2 := rk_le (s := s) hi' hj'
  have h3 := rk_inj hi hj hi' hj' (by omega) h1
  simp only [Prod.mk.injEq, Fin.ext_iff]; omega

theorem alphaInvFun_bijective (n m : ℕ) (s : ℤ) : Function.Bijective (alphaInvFun n m s) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨alphaInvFun_injective n m s, (Fintype.card_congr (cg n m)).symm⟩

/-- The associativity `(L(n) ⊗ L(m)) ⊙ X ≃ L(n) ⊙ (L(m) ⊙ X)` for `X` with start `s`. -/
noncomputable def alpha (n m : ℕ) (s : ℤ) : Strings n m ≃ Fin (n + 1) × Fin (m + 1) :=
  (Equiv.ofBijective (alphaInvFun n m s) (alphaInvFun_bijective n m s)).symm

theorem alpha_symm_apply (n m : ℕ) (s : ℤ) (y : Fin (n + 1) × Fin (m + 1)) :
    (alpha n m s).symm y = alphaInvFun n m s y := rfl

/-! ## Coherence -/

/-- A choice of bijections `(L(n) ⊗ L(m)) ⊙ X ≃ L(n) ⊙ (L(m) ⊙ X)` that depends on `X` only through
its start. -/
abbrev Associativity := ∀ n m : ℕ, ℤ → (Strings n m ≃ Fin (n + 1) × Fin (m + 1))

namespace Associativity

variable (A : Associativity) (n m p : ℕ) (s : ℤ)

/-- The associativity read on elements of `L(n) ⊗ L(m)`. -/
noncomputable def onTensor : Fin (n + 1) × Fin (m + 1) ≃ Fin (n + 1) × Fin (m + 1) :=
  (cg n m).symm.trans (A n m s)

/-- `((E ⊗ F) ⊗ G) ⊙ X → (E ⊗ F) ⊙ (G ⊙ X) → E ⊙ (F ⊙ (G ⊙ X))` for `E = L(n)`, `F = L(m)`,
`G = L(p)`. The first map is taken on each component `L(n + m - 2a)` of `E ⊗ F`. -/
noncomputable def path₁ (w : Fin (n + 1) × Fin (m + 1) × Fin (p + 1)) :
    Fin (n + 1) × Fin (m + 1) × Fin (p + 1) :=
  let x := (cg n m).symm (w.1, w.2.1)
  let y := A.onTensor (n + m - 2 * x.1) p s (x.2, w.2.2)
  let z := A.onTensor n m (s + p - 2 * y.2) (cg n m ⟨x.1, y.1⟩)
  (z.1, z.2, y.2)

/-- `(E ⊗ (F ⊗ G)) ⊙ X → E ⊙ ((F ⊗ G) ⊙ X) → E ⊙ (F ⊙ (G ⊙ X))`. The first map is taken on each
component `L(m + p - 2b)` of `F ⊗ G`. -/
noncomputable def path₂ (w : Fin (n + 1) × Fin (m + 1) × Fin (p + 1)) :
    Fin (n + 1) × Fin (m + 1) × Fin (p + 1) :=
  let x := (cg m p).symm w.2
  let y := A.onTensor n (m + p - 2 * x.1) s (w.1, x.2)
  (y.1, A.onTensor m p s (cg m p ⟨x.1, y.2⟩))

/-- An associativity is coherent if it preserves starts and shifts and satisfies the pentagon and
the unit laws. The associativity of `⊗` itself is the identity on triples. -/
structure IsCoherent : Prop where
  preserves (n m : ℕ) (X : Comp) (x : Strings n m) :
    rightFamily n m X (A n m X.1 x) = leftFamily n m X x
  pentagon (n m p : ℕ) (s : ℤ) : A.path₁ n m p s = A.path₂ n m p s
  unit_left (m : ℕ) (s : ℤ) : A 0 m s = cg 0 m
  unit_right (n : ℕ) (s : ℤ) : A n 0 s = cg n 0

end Associativity

theorem alpha_preserves (n m : ℕ) (X : Comp) (x : Strings n m) :
    rightFamily n m X (alpha n m X.1 x) = leftFamily n m X x := by
  obtain ⟨y, rfl⟩ := (alpha n m X.1).symm.surjective x
  rw [Equiv.apply_symm_apply, alpha_symm_apply]
  obtain ⟨i, j⟩ := y
  have hi := Nat.le_of_lt_succ i.2; have hj := Nat.le_of_lt_succ j.2
  have hb := rk_le (s := X.1) hi hj
  have hg := gain_rk (s := X.1) hi hj
  have e1 : X.1 + m - 2 * (j : ℤ) + n - 2 * (i : ℤ) = X.1 + n + m - 2 * (i + j) := by ring
  have e2 : X.1 + ((n + m - 2 * rk n m X.1 i j : ℕ) : ℤ) -
      2 * ((i + j - rk n m X.1 i j : ℕ) : ℤ) = X.1 + n + m - 2 * (i + j) := by omega
  simp only [rightFamily, leftFamily, Odot, alphaInvFun, e1, e2, hg]
  rw [add_assoc X.2]

/-- The two inverse paths agree. -/
private theorem inv_paths (n m p : ℕ) (s : ℤ) (e : Fin (n + 1)) (f : Fin (m + 1))
    (g : Fin (p + 1)) :
    (let x := alphaInvFun n m (s + p - 2 * g) (e, f)
     let y := cgFun (n + m - 2 * x.1) p (alphaInvFun (n + m - 2 * x.1) p s (x.2, g))
     let z := cgFun n m ⟨x.1, y.1⟩
     (z.1, z.2, y.2)) =
    (let x := alphaInvFun m p s (f, g)
     let y := cgFun n (m + p - 2 * x.1) (alphaInvFun n (m + p - 2 * x.1) s (e, x.2))
     (y.1, cgFun m p ⟨x.1, y.2⟩)) := by
  have he := Nat.le_of_lt_succ e.2; have hf := Nat.le_of_lt_succ f.2
  have hg := Nat.le_of_lt_succ g.2
  simp only [alphaInvFun, cgFun, Prod.mk.injEq, Fin.ext_iff]
  generalize e.val = e at *; generalize f.val = f at *; generalize g.val = g at *
  obtain ⟨a, ha⟩ : ∃ a, a = rk n m (s + p - 2 * g) e f := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = rk m p s f g := ⟨_, rfl⟩
  have ba := rk_le (s := s + p - 2 * g) he hf; have bb := rk_le (s := s) hf hg
  rw [← ha] at ba ⊢; rw [← hb] at bb ⊢
  have hk : e + f - a ≤ n + m - 2 * a := by omega
  have hj : f + g - b ≤ m + p - 2 * b := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = rk (n + m - 2 * a) p s (e + f - a) g := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = rk n (m + p - 2 * b) s e (f + g - b) := ⟨_, rfl⟩
  have bc := rk_le (s := s) hk hg; have bc' := rk_le (s := s) he hj
  rw [← hc] at bc ⊢; rw [← hc'] at bc' ⊢
  have h1 := hook_cgN bc.1 (e + f - a + g - c)
  have h2 := hook_cgN ba.1 (cgN (n + m - 2 * a) c (e + f - a + g - c)).1
  have h3 := hook_cgN bc'.1 (e + (f + g - b) - c')
  have h4 := hook_cgN bb.1 (cgN n c' (e + (f + g - b) - c')).2
  have r1 : ((n + m - 2 * a : ℕ) : ℤ) = n + m - 2 * a := by omega
  have r2 : ((e + f - a : ℕ) : ℤ) = e + f - a := by omega
  have r3 : ((m + p - 2 * b : ℕ) : ℤ) = m + p - 2 * b := by omega
  have r4 : ((f + g - b : ℕ) : ℤ) = f + g - b := by omega
  have r5 : ((e + f - a + g - c : ℕ) : ℤ) = e + f - a + g - c := by omega
  have r6 : ((e + (f + g - b) - c' : ℕ) : ℤ) = e + (f + g - b) - c' := by omega
  rw [r1, r5] at h1; rw [r6] at h3
  have hv : s + ((m + p - 2 * b : ℕ) : ℤ) - 2 * ((f + g - b : ℕ) : ℤ) =
      s + p - 2 * g + m - 2 * f := by omega
  zify
  rcases le_or_gt (s + p - 2 * g) (-1) with hu | hu <;>
    rcases le_or_gt (s + p - 2 * g + m - 2 * f) (-1) with hw | hw
  · have qa := rk_neg hw he; have qb := rk_neg hu hf; have qc := rk_neg hu hk
    have qc' := rk_neg (hv.trans_le hw) he
    rw [← ha] at qa; rw [← hb] at qb; rw [← hc, r1, r2] at qc; rw [← hc', r3, r4] at qc'
    exact pentagon_nn (by omega) (by omega) (by omega) (by omega) (by omega) hu hw qa qc qb qc'
      h1 h2 h3 h4
  · have qa := rk_pos (n := n) (i := e) (Int.add_one_le_of_lt hw) hf
    have qb := rk_neg hu hf; have qc := rk_neg hu hk
    have qc' := rk_pos (n := n) (i := e) (hv ▸ Int.add_one_le_of_lt hw) hj
    rw [← ha] at qa; rw [← hb] at qb; rw [← hc, r1, r2] at qc; rw [← hc', r3, r4] at qc'
    exact pentagon_np (by omega) (by omega) (by omega) (by omega) (by omega) hu
      (Int.add_one_le_of_lt hw) qa qc qb qc' h1 h2 h3 h4
  · have qa := rk_neg hw he
    have qb := rk_pos (n := m) (i := f) (Int.add_one_le_of_lt hu) hg
    have qc := rk_pos (n := n + m - 2 * a) (i := e + f - a) (Int.add_one_le_of_lt hu) hg
    have qc' := rk_neg (hv.trans_le hw) he
    rw [← ha] at qa; rw [← hb] at qb; rw [← hc, r2] at qc; rw [← hc', r3, r4] at qc'
    exact pentagon_pn (by omega) (by omega) (by omega) (by omega) (by omega)
      (Int.add_one_le_of_lt hu) hw qa qc qb qc' h1 h2 h3 h4
  · have qa := rk_pos (n := n) (i := e) (Int.add_one_le_of_lt hw) hf
    have qb := rk_pos (n := m) (i := f) (Int.add_one_le_of_lt hu) hg
    have qc := rk_pos (n := n + m - 2 * a) (i := e + f - a) (Int.add_one_le_of_lt hu) hg
    have qc' := rk_pos (n := n) (i := e) (hv ▸ Int.add_one_le_of_lt hw) hj
    rw [← ha] at qa; rw [← hb] at qb; rw [← hc, r2] at qc; rw [← hc', r3, r4] at qc'
    exact pentagon_pp (by omega) (by omega) (by omega) (by omega)
      (Int.add_one_le_of_lt hw) qa qc qb qc' h1 h2 h3 h4

private theorem onTensor_cg (n m : ℕ) (s : ℤ) (y : Fin (n + 1) × Fin (m + 1)) :
    Associativity.onTensor alpha n m s (cgFun n m (alphaInvFun n m s y)) = y := by
  rw [← cg_apply, ← alpha_symm_apply, Associativity.onTensor, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem path₁_cg (A : Associativity) (n m p : ℕ) (s : ℤ) (x : Strings n m)
    (g : Fin (p + 1)) : A.path₁ n m p s ((cgFun n m x).1, (cgFun n m x).2, g) =
      (let y := A.onTensor (n + m - 2 * x.1) p s (x.2, g)
       let z := A.onTensor n m (s + p - 2 * y.2) (cgFun n m ⟨x.1, y.1⟩)
       (z.1, z.2, y.2)) := by
  unfold Associativity.path₁
  have h : (cg n m).symm ((cgFun n m x).1, (cgFun n m x).2) = x := (cg n m).symm_apply_apply x
  dsimp only
  rw [h]; rfl

private theorem path₂_cg (A : Associativity) (n m p : ℕ) (s : ℤ) (e : Fin (n + 1))
    (x : Strings m p) : A.path₂ n m p s (e, cgFun m p x) =
      (let y := A.onTensor n (m + p - 2 * x.1) s (e, x.2)
       (y.1, A.onTensor m p s (cgFun m p ⟨x.1, y.2⟩))) := by
  unfold Associativity.path₂
  have h : (cg m p).symm (cgFun m p x) = x := (cg m p).symm_apply_apply x
  rw [h]; rfl

/-- The pentagon for `alpha`. -/
theorem alpha_pentagon (n m p : ℕ) (s : ℤ) :
    Associativity.path₁ alpha n m p s = Associativity.path₂ alpha n m p s := by
  let q (w : Fin (n + 1) × Fin (m + 1) × Fin (p + 1)) : Fin (n + 1) × Fin (m + 1) × Fin (p + 1) :=
    let x := alphaInvFun n m (s + p - 2 * w.2.2) (w.1, w.2.1)
    let y := cgFun (n + m - 2 * x.1) p (alphaInvFun (n + m - 2 * x.1) p s (x.2, w.2.2))
    let z := cgFun n m ⟨x.1, y.1⟩
    (z.1, z.2, y.2)
  have h1 : ∀ w, Associativity.path₁ alpha n m p s (q w) = w := by
    rintro ⟨e, f, g⟩
    simp only [q]
    rw [path₁_cg]
    simp only [Prod.mk.eta, onTensor_cg, Sigma.eta]
  have h2 : ∀ w, Associativity.path₂ alpha n m p s (q w) = w := by
    rintro ⟨e, f, g⟩
    have h := inv_paths n m p s e f g
    simp only [q]
    rw [h]
    rw [path₂_cg]
    simp only [Prod.mk.eta, onTensor_cg, Sigma.eta]
  have hq : Function.Surjective q :=
    Finite.surjective_of_injective (Function.LeftInverse.injective h1)
  funext w
  obtain ⟨w, rfl⟩ := hq w
  rw [h1, h2]

private theorem alpha_eq_cg {n m : ℕ} (s : ℤ) (h : n = 0 ∨ m = 0) : alpha n m s = cg n m := by
  apply Equiv.symm_bijective.injective
  ext1 y
  rw [Equiv.eq_symm_apply, alpha_symm_apply, cg_apply]
  obtain ⟨i, j⟩ := y
  have hi := Nat.le_of_lt_succ i.2; have hj := Nat.le_of_lt_succ j.2
  have hb := rk_le (s := s) hi hj
  have hk := hook_cgN hb.1 (i + j - rk n m s i j)
  simp only [alphaInvFun, cgFun, Prod.mk.injEq, Fin.ext_iff]
  unfold Hook at hk
  omega

/-- **`alpha` is coherent.** The finite crystals act on components with associativity `alpha`,
shifts included, so that the pentagon and the unit laws hold. -/
theorem alpha_isCoherent : Associativity.IsCoherent alpha where
  preserves := alpha_preserves
  pentagon := alpha_pentagon
  unit_left _ s := alpha_eq_cg s (.inl rfl)
  unit_right _ s := alpha_eq_cg s (.inr rfl)

end CrystalSL2
