import CrystalSL2.HarishChandra
import TauCeti.RepresentationTheory.Crystal.Kashiwara.Tensor
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions

/-!
# Harish-Chandra strings as Kashiwara crystals

TauCeti's `KashiwaraCrystal` allows infinite strings, with `ε, φ` in `ℤ ∪ {−∞}`. This file asks
whether the chapter's one-sided strings `HC` fit into it, over the rank-one datum `D1` of `sl₂`.

* `Lk n`: the crystal `L(n)` as a `KashiwaraCrystal`.
* `verma t`: the string of a Verma module of highest weight `t` (`B(∞) ⊗ T_t`), infinite downwards.
* `opp t`: its dual, of lowest weight `t`, infinite upwards; the chapter's orientation.
* `tensor_verma_eq`: `L(n) ⊗ verma t` is the disjoint union of the strings `verma (t + n - 2k)`,
  `0 ≤ k ≤ n`, through an explicit bijection `hook`.
* `tops_eq_odot`: these highest weights are the starts of `Comp.odot n (t, a)`, for every shift `a`.
* `opp_tensor_f_eq_none_iff`, `opp_tensor_wt_bottom`: the same with `opp t` on the left.
* `no_rho_step`: neighbours on a string differ by `α = 2ρ`, never by `ρ`. So the chapter's strings,
  whose vertices `λ, λ + ρ, λ + 2ρ, …` differ by `ρ`, are not crystals with their own weights.

The explanation and the exact bijection are in `notes/kashiwara_embedding.md`.
-/

namespace CrystalSL2.Kashiwara

open TauCeti Module

/-- The rank-one Cartan datum: coweights `ℤ`, coroot `h = 1`, weights `Hom(ℤ, ℤ)`, root `α = 2`. -/
noncomputable def D1 : CartanDatum Unit (Dual ℤ ℤ) ℤ :=
  CartanDatum.rankOne (2 • LinearMap.id) 1 (by simp)

/-- The weight `k`, in units of `ρ`: the map `h ↦ k h`. -/
def w (k : ℤ) : Dual ℤ ℤ := k • LinearMap.id

theorem pairing_w (k : ℤ) (u : Unit) : D1.pairing (w k) (D1.coroot u) = k := by
  simp [D1, w]

theorem root_eq (u : Unit) : D1.root u = w 2 := by simp [D1, w]

theorem w_add (a b : ℤ) : w a + w b = w (a + b) := by simp [w, add_smul]

theorem w_injective : Function.Injective w := fun a b h => by
  simpa [w] using LinearMap.congr_fun h 1

theorem w_add_root (a : ℤ) (u : Unit) : w a + D1.root u = w (a + 2) := by
  rw [root_eq, w_add]

/-! ## The finite crystals -/

/-- `L(n)` as a Kashiwara crystal: `k` stands for `f̃ᵏ` of the highest element. -/
def Lk (n : ℕ) : KashiwaraCrystal D1 (Fin (n + 1)) where
  wt k := w (n - 2 * k)
  e _ k := if h : 0 < k.val then some ⟨k - 1, by omega⟩ else none
  f _ k := if h : k.val < n then some ⟨k + 1, by omega⟩ else none
  ε _ k := ((k.val : ℤ) : WithBot ℤ)
  φ _ k := (((n : ℤ) - k : ℤ) : WithBot ℤ)
  φ_eq_ε_add u k := by
    rw [pairing_w, ← WithBot.coe_add]; congr 1; omega
  f_eq_some_iff {u x y} := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    dsimp only
    constructor <;> intro h <;> split_ifs at h with h1 <;> cases h <;>
      rw [dite_eq_left_of_eq_true (eq_true (by omega))] <;>
      simp only [Option.some.injEq, Fin.mk.injEq] <;> omega
  wt_of_e_eq_some {u x y} h := by
    split_ifs at h with hx
    cases h
    rw [w_add_root]; congr 1; dsimp only; omega
  ε_of_e_eq_some {u x y} h := by
    split_ifs at h with hx
    cases h
    rw [← WithBot.coe_one, ← WithBot.coe_add]; congr 1; dsimp only; omega
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

section LkLemmas
variable (n : ℕ) (u : Unit) (x : Fin (n + 1))
@[simp] theorem Lk_wt : (Lk n).wt x = w (n - 2 * x) := rfl
@[simp] theorem Lk_ε : (Lk n).ε u x = ((x.val : ℤ) : WithBot ℤ) := rfl
@[simp] theorem Lk_φ : (Lk n).φ u x = (((n : ℤ) - x : ℤ) : WithBot ℤ) := rfl
theorem Lk_e : (Lk n).e u x = if h : 0 < x.val then some ⟨x - 1, by omega⟩ else none := rfl
theorem Lk_f : (Lk n).f u x = if h : x.val < n then some ⟨x + 1, by omega⟩ else none := rfl
end LkLemmas

/-! ## Two infinite strings -/

/-- The string of a Verma module of highest weight `t`, or `B(∞) ⊗ T_t` for `sl₂`: `b₀` is the top,
`f̃ bₖ = bₖ₊₁` never vanishes, `wt bₖ = t - 2k`, `εbₖ = k`, `φbₖ = t - k`. -/
def verma (t : ℤ) : KashiwaraCrystal D1 ℕ where
  wt k := w (t - 2 * k)
  e _ k := if 0 < k then some (k - 1) else none
  f _ k := some (k + 1)
  ε _ k := ((k : ℤ) : WithBot ℤ)
  φ _ k := ((t - k : ℤ) : WithBot ℤ)
  φ_eq_ε_add u k := by
    rw [pairing_w, ← WithBot.coe_add]; congr 1; omega
  f_eq_some_iff {u x y} := by
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; rw [ite_eq_left (by omega), Nat.add_sub_cancel]
    · intro h; split_ifs at h with h1; cases h; omega
  wt_of_e_eq_some {u x y} h := by
    split_ifs at h with h1
    cases h
    rw [w_add_root]; congr 1; omega
  ε_of_e_eq_some {u x y} h := by
    split_ifs at h with h1
    cases h
    rw [← WithBot.coe_one, ← WithBot.coe_add]; congr 1; omega
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

/-- The dual string, of lowest weight `t`: `b₀` is the bottom, `ẽ bₖ = bₖ₊₁` never vanishes,
`wt bₖ = t + 2k`, `εbₖ = -t - k`, `φbₖ = k`. It is `verma (-t)` with `ẽ` and `f̃`, `ε` and `φ`
exchanged and the weights negated. -/
def opp (t : ℤ) : KashiwaraCrystal D1 ℕ where
  wt k := w (t + 2 * k)
  e _ k := some (k + 1)
  f _ k := if 0 < k then some (k - 1) else none
  ε _ k := ((-t - k : ℤ) : WithBot ℤ)
  φ _ k := ((k : ℤ) : WithBot ℤ)
  φ_eq_ε_add u k := by
    rw [pairing_w, ← WithBot.coe_add]; congr 1; omega
  f_eq_some_iff {u x y} := by
    simp only [Option.some.injEq]
    constructor
    · intro h; split_ifs at h with h1; cases h; omega
    · rintro rfl; rw [ite_eq_left (by omega), Nat.add_sub_cancel]
  wt_of_e_eq_some {u x y} h := by
    cases h
    rw [w_add_root]; congr 1; omega
  ε_of_e_eq_some {u x y} h := by
    cases h
    rw [← WithBot.coe_one, ← WithBot.coe_add]; congr 1; omega
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

section StringLemmas
variable (t : ℤ) (u : Unit) (k : ℕ)
@[simp] theorem verma_wt : (verma t).wt k = w (t - 2 * k) := rfl
@[simp] theorem verma_ε : (verma t).ε u k = ((k : ℤ) : WithBot ℤ) := rfl
@[simp] theorem verma_φ : (verma t).φ u k = ((t - k : ℤ) : WithBot ℤ) := rfl
@[simp] theorem verma_f : (verma t).f u k = some (k + 1) := rfl
theorem verma_e : (verma t).e u k = if 0 < k then some (k - 1) else none := rfl
@[simp] theorem opp_wt : (opp t).wt k = w (t + 2 * k) := rfl
@[simp] theorem opp_ε : (opp t).ε u k = ((-t - k : ℤ) : WithBot ℤ) := rfl
@[simp] theorem opp_φ : (opp t).φ u k = ((k : ℤ) : WithBot ℤ) := rfl
@[simp] theorem opp_e : (opp t).e u k = some (k + 1) := rfl
theorem opp_f : (opp t).f u k = if 0 < k then some (k - 1) else none := rfl
end StringLemmas

/-! ## `L(n) ⊗ verma t` -/

section VermaRight

variable (n : ℕ) (t : ℤ)

/-- The ends of the strings in `L(n) ⊗ verma t`: `ẽ (x, k) = 0` exactly for `x = 0` and `k ≤ n`. -/
theorem tensor_verma_e_eq_none_iff (x : Fin (n + 1)) (k : ℕ) :
    ((Lk n).tensor (verma t)).e () (x, k) = none ↔ x.val = 0 ∧ k ≤ n := by
  rw [KashiwaraCrystal.tensor_e]
  dsimp only
  rw [verma_ε, Lk_φ]
  by_cases h : (k : ℤ) ≤ n - x
  · rw [ite_eq_left (WithBot.coe_le_coe.2 h), Option.map_eq_none_iff, Lk_e]
    split_ifs with h1 <;> simp only [false_iff, true_iff, not_and, not_le] <;> omega
  · rw [ite_eq_right (fun h' => h (WithBot.coe_le_coe.1 h')), Option.map_eq_none_iff, verma_e]
    split_ifs with h1 <;> simp only [false_iff, true_iff, not_and, not_le] <;> omega

/-- `f̃` never vanishes on `L(n) ⊗ verma t`: every string is infinite downwards. -/
theorem tensor_verma_f_ne_none (p : Fin (n + 1) × ℕ) :
    ((Lk n).tensor (verma t)).f () p ≠ none := by
  obtain ⟨x, k⟩ := p
  rw [KashiwaraCrystal.tensor_f]
  dsimp only
  rw [verma_ε, Lk_φ]
  by_cases h : (k : ℤ) < n - x
  · rw [ite_eq_left (WithBot.coe_lt_coe.2 h), Lk_f, dite_eq_left_of_eq_true (eq_true (by omega))]
    simp
  · rw [ite_eq_right (fun h' => h (WithBot.coe_lt_coe.1 h')), verma_f]
    simp

/-- The top `(0, k)` has weight `t + n - 2k`. -/
theorem tensor_verma_wt_top (k : ℕ) :
    ((Lk n).tensor (verma t)).wt (0, k) = w (t + n - 2 * k) := by
  rw [KashiwaraCrystal.tensor_wt, Lk_wt, verma_wt, w_add]; congr 1; simp; ring

/-- The highest weights of `L(n) ⊗ verma t` are the starts of `Comp.odot n (t, a)`, for every
shift `a`. -/
theorem tops_eq_odot (a : ℕ) :
    (Multiset.range (n + 1)).map (fun k : ℕ => t + n - 2 * k) =
      (Comp.odot n (t, a)).map Prod.fst := by
  simp [Comp.odot, Multiset.map_map]

end VermaRight

/-! ## The decomposition of `L(n) ⊗ verma t` -/

section Decomposition

variable (n : ℕ) (t : ℤ)

/-- The disjoint union of the strings `verma (t + n - 2k)`, `0 ≤ k ≤ n`; the element `(k, m)` is
`bₘ` in string `k`. -/
def vermaSum : KashiwaraCrystal D1 (Fin (n + 1) × ℕ) where
  wt p := w (t + n - 2 * p.1 - 2 * p.2)
  e _ p := if 0 < p.2 then some (p.1, p.2 - 1) else none
  f _ p := some (p.1, p.2 + 1)
  ε _ p := ((p.2 : ℤ) : WithBot ℤ)
  φ _ p := ((t + n - 2 * p.1 - p.2 : ℤ) : WithBot ℤ)
  φ_eq_ε_add u p := by
    rw [pairing_w, ← WithBot.coe_add]; congr 1; omega
  f_eq_some_iff {u x y} := by
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; rw [ite_eq_left (by omega)]; simp
    · intro h; split_ifs at h with h1; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  wt_of_e_eq_some {u x y} h := by
    split_ifs at h with h1
    cases h
    rw [w_add_root]; congr 1; dsimp only; omega
  ε_of_e_eq_some {u x y} h := by
    split_ifs at h with h1
    cases h
    rw [← WithBot.coe_one, ← WithBot.coe_add]; congr 1; dsimp only; omega
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

/-- Step `m` of string `k` in `L(n) ⊗ verma t`: `f̃` first moves the left factor, then the right
one, as for Clebsch–Gordan (`cgMap`). -/
def hookFun (p : Fin (n + 1) × ℕ) : Fin (n + 1) × ℕ :=
  if h : p.2 ≤ n - p.1 then (⟨p.2, by omega⟩, p.1) else (⟨n - p.1, by omega⟩, p.1 + p.2 - (n - p.1))

/-- The inverse of `hookFun`. -/
def hookInv (q : Fin (n + 1) × ℕ) : Fin (n + 1) × ℕ :=
  if h : q.1 + q.2 ≤ n then (⟨q.2, by omega⟩, q.1) else (⟨n - q.1, by omega⟩, q.2 + 2 * q.1 - n)

theorem hookFun_of_le {k : Fin (n + 1)} {m : ℕ} (h : m ≤ n - k) :
    hookFun n (k, m) = ((⟨m, by have := k.2; omega⟩ : Fin (n + 1)), (k : ℕ)) := by
  unfold hookFun
  rw [dite_eq_left_of_eq_true (eq_true h)]

theorem hookFun_of_lt {k : Fin (n + 1)} {m : ℕ} (h : ¬ m ≤ n - k) :
    hookFun n (k, m) = ((⟨n - k, by omega⟩ : Fin (n + 1)), k + m - (n - k)) := by
  unfold hookFun
  rw [dite_eq_right_of_eq_false (eq_false h)]

theorem hookInv_of_le {x : Fin (n + 1)} {y : ℕ} (h : x + y ≤ n) :
    hookInv n (x, y) = ((⟨y, by omega⟩ : Fin (n + 1)), (x : ℕ)) := by
  unfold hookInv
  rw [dite_eq_left_of_eq_true (eq_true h)]

theorem hookInv_of_lt {x : Fin (n + 1)} {y : ℕ} (h : ¬ x + y ≤ n) :
    hookInv n (x, y) = ((⟨n - x, by omega⟩ : Fin (n + 1)), y + 2 * x - n) := by
  unfold hookInv
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- The bijection between the disjoint union of strings and `L(n) ⊗ verma t`. -/
def hook : Fin (n + 1) × ℕ ≃ Fin (n + 1) × ℕ where
  toFun := hookFun n
  invFun := hookInv n
  left_inv := by
    rintro ⟨k, m⟩
    have hk := k.2
    by_cases h : m ≤ n - k
    · rw [hookFun_of_le n h, hookInv_of_le n (by dsimp only; omega)]
    · rw [hookFun_of_lt n h, hookInv_of_lt n (by dsimp only; omega)]
      simp only [Prod.mk.injEq, Fin.ext_iff]; omega
  right_inv := by
    rintro ⟨x, y⟩
    have hx := x.2
    by_cases h : x + y ≤ n
    · rw [hookInv_of_le n h, hookFun_of_le n (by dsimp only; omega)]
    · rw [hookInv_of_lt n h, hookFun_of_lt n (by dsimp only; omega)]
      simp only [Prod.mk.injEq, Fin.ext_iff]; omega

theorem hook_apply (p : Fin (n + 1) × ℕ) : hook n p = hookFun n p := rfl

theorem tensor_verma_ε (x : Fin (n + 1)) (k : ℕ) :
    ((Lk n).tensor (verma t)).ε () (x, k) = ((max (x : ℤ) (k - (n - 2 * x)) : ℤ) : WithBot ℤ) := by
  rw [KashiwaraCrystal.tensor_ε]
  dsimp only
  rw [Lk_ε, verma_ε, Lk_wt, pairing_w, ← WithBot.coe_add, ← WithBot.coe_max]
  congr 2

/-- **`L(n) ⊗ verma t` is the disjoint union of the strings `verma (t + n - 2k)`, `0 ≤ k ≤ n`**,
through the bijection `hook`. -/
theorem tensor_verma_eq : (Lk n).tensor (verma t) = (vermaSum n t).transport (hook n) := by
  refine KashiwaraCrystal.ext ?_ ?_ ?_
  · funext y
    obtain ⟨⟨k, m⟩, rfl⟩ := (hook n).surjective y
    rw [KashiwaraCrystal.transport_wt, Equiv.symm_apply_apply]
    by_cases h : m ≤ n - k
    · rw [hook_apply, hookFun_of_le n h, KashiwaraCrystal.tensor_wt, Lk_wt, verma_wt, w_add]
      simp only [vermaSum]; congr 1; omega
    · rw [hook_apply, hookFun_of_lt n h, KashiwaraCrystal.tensor_wt, Lk_wt, verma_wt, w_add]
      simp only [vermaSum]; congr 1; omega
  · funext u y
    obtain ⟨⟨k, m⟩, rfl⟩ := (hook n).surjective y
    rw [KashiwaraCrystal.transport_e, Equiv.symm_apply_apply]
    have hk := k.2
    by_cases h : m ≤ n - k
    · rw [hook_apply, hookFun_of_le n h, KashiwaraCrystal.tensor_e]
      dsimp only
      rw [verma_ε, Lk_φ, ite_eq_left (WithBot.coe_le_coe.2 (by dsimp only; omega)), Lk_e]
      simp only [vermaSum]
      by_cases hm : 0 < m
      · rw [dite_eq_left_of_eq_true (eq_true hm), ite_eq_left hm]
        simp only [Option.map_some, Option.some.injEq]
        rw [hook_apply, hookFun_of_le n (by omega)]
      · rw [dite_eq_right_of_eq_false (eq_false hm), ite_eq_right hm]; rfl
    · rw [hook_apply, hookFun_of_lt n h, KashiwaraCrystal.tensor_e]
      dsimp only
      rw [verma_ε, Lk_φ, ite_eq_right (fun h' => by
          have := WithBot.coe_le_coe.1 h'; dsimp only at this; omega),
        verma_e, ite_eq_left (by omega)]
      simp only [vermaSum, ite_eq_left (show 0 < m by omega), Option.map_some, Option.some.injEq]
      by_cases h2 : m - 1 ≤ n - k
      · rw [hook_apply, hookFun_of_le n h2]; simp only [Prod.mk.injEq, Fin.ext_iff]; omega
      · rw [hook_apply, hookFun_of_lt n h2, Prod.mk.injEq]; exact ⟨rfl, by omega⟩
  · funext u y
    obtain ⟨⟨k, m⟩, rfl⟩ := (hook n).surjective y
    rw [KashiwaraCrystal.transport_ε, Equiv.symm_apply_apply]
    by_cases h : m ≤ n - k
    · rw [hook_apply, hookFun_of_le n h, tensor_verma_ε]
      simp only [vermaSum]; congr 1; omega
    · rw [hook_apply, hookFun_of_lt n h, tensor_verma_ε]
      simp only [vermaSum]; congr 1; omega

end Decomposition

/-! ## `opp t ⊗ L(n)` -/

section OppLeft

variable (n : ℕ) (t : ℤ)

/-- The ends of the strings in `opp t ⊗ L(n)`: `f̃ (k, x) = 0` exactly for `x = n` and `k ≤ n`. -/
theorem opp_tensor_f_eq_none_iff (k : ℕ) (x : Fin (n + 1)) :
    ((opp t).tensor (Lk n)).f () (k, x) = none ↔ x.val = n ∧ k ≤ n := by
  rw [KashiwaraCrystal.tensor_f]
  dsimp only
  rw [Lk_ε, opp_φ]
  by_cases h : (x : ℤ) < k
  · rw [ite_eq_left (WithBot.coe_lt_coe.2 h), Option.map_eq_none_iff, opp_f]
    split_ifs with h1 <;> simp <;> omega
  · rw [ite_eq_right (fun h' => h (WithBot.coe_lt_coe.1 h')), Option.map_eq_none_iff, Lk_f]
    split_ifs with h1 <;> simp <;> omega

/-- `ẽ` never vanishes on `opp t ⊗ L(n)`: every string is infinite upwards. -/
theorem opp_tensor_e_ne_none (p : ℕ × Fin (n + 1)) :
    ((opp t).tensor (Lk n)).e () p ≠ none := by
  obtain ⟨k, x⟩ := p
  rw [KashiwaraCrystal.tensor_e]
  dsimp only
  rw [Lk_ε, opp_φ]
  by_cases h : (x : ℤ) ≤ k
  · rw [ite_eq_left (WithBot.coe_le_coe.2 h), opp_e]
    simp
  · rw [ite_eq_right (fun h' => h (WithBot.coe_le_coe.1 h')), Lk_e,
      dite_eq_left_of_eq_true (eq_true (by omega))]
    simp

/-- With `opp t` on the right instead, the strings do not decompose as for `⊙`: every `(n, k)` with
`t + k > 0` is an end of an `f̃`-string, so there are infinitely many ends. -/
theorem tensor_opp_f_last (k : ℕ) (hk : 0 < t + k) :
    ((Lk n).tensor (opp t)).f () (Fin.last n, k) = none := by
  rw [KashiwaraCrystal.tensor_f]
  dsimp only
  rw [opp_ε, Lk_φ, ite_eq_left (WithBot.coe_lt_coe.2 (by simp; omega)), Lk_f,
    dite_eq_right_of_eq_false (eq_false (by simp))]
  rfl

/-- The bottom `(k, n)` has weight `t - n + 2k`. -/
theorem opp_tensor_wt_bottom (k : ℕ) :
    ((opp t).tensor (Lk n)).wt (k, Fin.last n) = w (t - n + 2 * k) := by
  rw [KashiwaraCrystal.tensor_wt, Lk_wt, opp_wt, w_add]; congr 1; simp; ring

end OppLeft

/-! ## Why the chapter's strings need new weights -/

/-- **Neighbours on a string differ by `2ρ`.** If `f̃` or `ẽ` joins `x` to `y` and `x` has weight
`sρ`, then `y` has weight `(s - 2)ρ` or `(s + 2)ρ`, never `(s ± 1)ρ`. -/
theorem no_rho_step {B : Type*} (c : KashiwaraCrystal D1 B) {x y : B}
    (h : c.f () x = some y ∨ c.e () x = some y) (s : ℤ) (hx : c.wt x = w s) :
    c.wt y ≠ w (s + 1) ∧ c.wt y ≠ w (s - 1) := by
  have hy : c.wt y = w (s - 2) ∨ c.wt y = w (s + 2) := by
    rcases h with h | h
    · left
      rw [c.wt_of_f_eq_some h, hx, root_eq, sub_eq_iff_eq_add, w_add]
      congr 1; ring
    · right
      rw [c.wt_of_e_eq_some h, hx, w_add_root]
  constructor <;> intro h' <;> rcases hy with hy | hy <;>
    have := w_injective (hy.symm.trans h') <;> omega

end CrystalSL2.Kashiwara
