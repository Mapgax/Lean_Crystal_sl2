import TauCeti.RepresentationTheory.Crystal.Tensor
import TauCeti.RepresentationTheory.Crystal.Sigma
import Mathlib.Tactic

/-!
# Finite-dimensional `sl₂`-crystals (chapter `kristal_tensor.tex`, §"Geeignete Kategorie 𝒞")

DRAFT FOR REVIEW. Weights are integers in units of `ρ`, so `α = 2` and `⟨H, wt b⟩ = wt b`.
In the chapter's notation `Ψ` (string function) is `φ` here, and `0` is `none`.
-/

namespace CrystalSL2

open TauCeti

/-! ## The root datum of `sl₂` -/

/-- The roots `α = 2` (index `true`) and `-α = -2` (index `false`). -/
def rootFun (i : Bool) : ℤ := if i then 2 else -2

/-- The coroots `±1`. -/
def corootFun (i : Bool) : ℤ := if i then 1 else -1

/-- The root datum of `SL₂`: weight lattice `ℤ = ℤρ`, roots `±2`, coroots `±1`. -/
def datum : RootDatum Bool ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := by
    constructor
    · constructor
      · intro a b h; simpa using LinearMap.congr_fun h 1
      · intro f; exact ⟨f 1, by ext; simp⟩
    · constructor
      · intro a b h; simpa using LinearMap.congr_fun h 1
      · intro f; exact ⟨f 1, by ext; simp⟩
  root := ⟨rootFun, by decide⟩
  coroot := ⟨corootFun, by decide⟩
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap false true
  reflectionPerm_root i j := by cases i <;> cases j <;> rfl
  reflectionPerm_coroot i j := by cases i <;> cases j <;> rfl

theorem datum_root (i : Bool) : datum.root i = rootFun i := rfl
theorem datum_coroot (i : Bool) : datum.coroot i = corootFun i := rfl
theorem datum_pairing (a c : ℤ) : datum.toLinearMap a c = a * c := rfl

/-- The base `{α}`. -/
def base : datum.Base where
  support := {true}
  linearIndepOn_root := by
    simp [LinearIndepOn, datum_root, rootFun]
  linearIndepOn_coroot := by
    simp [LinearIndepOn, datum_coroot, corootFun]
  root_mem_or_neg_mem i := by
    have h : (2 : ℤ) ∈ AddSubmonoid.closure (datum.root '' (({true} : Finset Bool) : Set Bool)) :=
      AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    cases i
    · exact Or.inr h
    · exact Or.inl h
  coroot_mem_or_neg_mem i := by
    have h : (1 : ℤ) ∈
        AddSubmonoid.closure (datum.coroot '' (({true} : Finset Bool) : Set Bool)) :=
      AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    cases i
    · exact Or.inr h
    · exact Or.inl h

/-- The unique simple root. -/
def α : base.support := ⟨true, Finset.mem_singleton_self true⟩

theorem eq_α (i : base.support) : i = α :=
  Subtype.ext (Finset.mem_singleton.1 i.2)

theorem root_α : datum.root (α : Bool) = 2 := rfl

theorem pairing_α (a : ℤ) : datum.toLinearMap a (datum.coroot (α : Bool)) = a := mul_one a

/-- A semiregular `sl₂`-crystal (chapter, Def. `kristal-def`, with the semiregularity the chapter
assumes from then on). -/
abbrev Crystal (B : Type) := NormalCrystal datum base B

/-! ## The irreducible crystals `L(n)` -/

/-- The crystal `L(n)`, with `n + 1` elements. The element `k` is `f̃ᵏ` of the highest element, so
it is the chapter's `e_{n-2k}`. -/
def L (n : ℕ) : Crystal (Fin (n + 1)) where
  wt k := (n : ℤ) - 2 * k
  e _ k := if h : 0 < k.val then some ⟨k - 1, by omega⟩ else none
  f _ k := if h : k.val < n then some ⟨k + 1, by omega⟩ else none
  ε _ k := k
  φ _ k := n - k
  f_eq_some_iff {_ x y} := by
    simp only [Option.dite_none_right_eq_some, Option.some.injEq, Fin.ext_iff]
    constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨?_, ?_⟩ <;> omega
  wt_of_e_eq_some {i x y} h := by
    rw [eq_α i]
    simp only [Option.dite_none_right_eq_some, Option.some.injEq, Fin.ext_iff] at h
    obtain ⟨h, h'⟩ := h
    rw [root_α]; omega
  ε_eq_zero_iff {_ x} := by
    by_cases h : 0 < x.val
    · simp only [h, dite_true, reduceCtorEq, iff_false]; omega
    · simp only [h, dite_false, iff_true]; omega
  ε_of_e_eq_some {i x y} h := by
    simp only [Option.dite_none_right_eq_some, Option.some.injEq, Fin.ext_iff] at h
    obtain ⟨h, h'⟩ := h
    omega
  φ_eq_zero_iff {_ x} := by have := x.2; split_ifs with h <;> simp <;> omega
  φ_sub_ε i x := by
    rw [eq_α i, pairing_α]; have := x.2; omega

/-! ## The tensor product rule (Satz `tensorprodukt-regel`), clause by clause

TauCeti's `NormalCrystal.tensor` has exactly the chapter's convention: on a tie `Ψ(b₁) = ε(b₂)`,
`ẽ` acts on the left factor and `f̃` on the right one. -/

section TensorRule

variable {B₁ B₂ : Type} (c : Crystal B₁) (d : Crystal B₂) (x : B₁) (y : B₂)

/-- Clause 1. -/
theorem rule_wt : (c.tensor d).wt (x, y) = c.wt x + d.wt y := rfl

/-- Clause 2: `ε(b₁⊗b₂) = max{ε(b₁), ε(b₂) - ⟨H, wt b₁⟩}`. -/
theorem rule_ε : ((c.tensor d).ε α (x, y) : ℤ) = max (c.ε α x : ℤ) (d.ε α y - c.wt x) := by
  have h := c.φ_sub_ε α x
  rw [pairing_α] at h
  simp only [NormalCrystal.tensor_ε]; omega

/-- Clause 3: `Ψ(b₁⊗b₂) = max{Ψ(b₁) + ⟨H, wt b₂⟩, Ψ(b₂)}`. -/
theorem rule_φ : ((c.tensor d).φ α (x, y) : ℤ) = max (c.φ α x + d.wt y : ℤ) (d.φ α y) := by
  have h := d.φ_sub_ε α y
  rw [pairing_α] at h
  simp only [NormalCrystal.tensor_φ]; omega

/-- Clause 4. -/
theorem rule_e : (c.tensor d).e α (x, y) =
    if c.φ α x ≥ d.ε α y then (c.e α x).map (·, y) else (d.e α y).map (x, ·) := by
  split_ifs with h
  · exact NormalCrystal.tensor_e_of_le h
  · exact NormalCrystal.tensor_e_of_lt (not_le.1 h)

/-- Clause 5. -/
theorem rule_f : (c.tensor d).f α (x, y) =
    if c.φ α x > d.ε α y then (c.f α x).map (·, y) else (d.f α y).map (x, ·) := by
  split_ifs with h
  · exact NormalCrystal.tensor_f_of_lt h
  · exact NormalCrystal.tensor_f_of_le (not_lt.1 h)

end TensorRule

/-! ## Clebsch–Gordan -/

theorem L_e_of_pos (n : ℕ) (k : Fin (n + 1)) (h : 0 < k.val) :
    (L n).e α k = some ⟨k - 1, by omega⟩ := dite_eq_left h

theorem L_e_of_zero (n : ℕ) (k : Fin (n + 1)) (h : k.val = 0) : (L n).e α k = none :=
  dite_eq_right (by omega)

/-- The direct bijection behind Clebsch–Gordan. The component `a` starts at `(0, a)`; `f̃` first
moves the left factor `n - a` times, then the right one. -/
def cgMap (n m : ℕ) (h : m ≤ n) (x : Σ a : Fin (m + 1), Fin (n + m - 2 * a + 1)) :
    Fin (n + 1) × Fin (m + 1) :=
  if hk : x.2.val ≤ n - x.1 then (⟨x.2, by omega⟩, x.1)
  else (⟨n - x.1, by omega⟩, ⟨x.2 + 2 * x.1 - n, by have := x.2.2; have := x.1.2; omega⟩)

theorem cgMap_bijective (n m : ℕ) (h : m ≤ n) : Function.Bijective (cgMap n m h) := by
  constructor
  · rintro ⟨a, k⟩ ⟨a', k'⟩ hx
    have h1 := a.2; have h2 := a'.2; have h3 := k.2; have h4 := k'.2
    have key : a.val = a'.val ∧ k.val = k'.val := by
      unfold cgMap at hx
      dsimp only at hx
      split_ifs at hx <;> simp only [Prod.mk.injEq, Fin.ext_iff] at hx <;> omega
    obtain ⟨ha, hk⟩ := key
    obtain rfl := Fin.ext ha
    obtain rfl := Fin.ext hk
    rfl
  · rintro ⟨i, j⟩
    have h1 := i.2; have h2 := j.2
    by_cases hij : i.val + j.val ≤ n
    · refine ⟨⟨j, ⟨i, by omega⟩⟩, ?_⟩
      unfold cgMap
      rw [dite_eq_left (by dsimp only; omega)]
    · refine ⟨⟨⟨n - i, by omega⟩, ⟨j + 2 * i - n, by dsimp only; omega⟩⟩, ?_⟩
      unfold cgMap
      rw [dite_eq_right (by dsimp only; omega)]
      simp only [Prod.mk.injEq, Fin.ext_iff]; omega

/-- `cgMap` as a strict isomorphism of crystals. -/
noncomputable def cgIso (n m : ℕ) (h : m ≤ n) :
    NormalCrystal.StrictIso (NormalCrystal.sigma fun a : Fin (m + 1) => L (n + m - 2 * a))
      ((L n).tensor (L m)) where
  toEquiv := Equiv.ofBijective (cgMap n m h) (cgMap_bijective n m h)
  wt_toFun := by
    rintro ⟨a, k⟩
    have h1 := a.2; have h3 := k.2
    change ((L n).tensor (L m)).wt (cgMap n m h ⟨a, k⟩) = (L (n + m - 2 * a)).wt k
    unfold cgMap
    split_ifs with hk <;> dsimp only at hk <;> rw [rule_wt] <;> simp only [L] <;> omega
  e_toFun := by
    rintro i ⟨a, k⟩
    rw [eq_α i]
    have h1 := a.2; have h3 := k.2
    change ((L n).tensor (L m)).e α (cgMap n m h ⟨a, k⟩) =
      (((L (n + m - 2 * a)).e α k).map (Sigma.mk a)).map (cgMap n m h)
    rw [rule_e]
    by_cases hk : k.val ≤ n - a
    · have e1 : cgMap n m h ⟨a, k⟩ = (⟨k, by omega⟩, a) := by
        unfold cgMap; rw [dite_eq_left hk]
      rw [e1, ite_eq_left (by simp only [L]; omega)]
      dsimp only
      by_cases h0 : 0 < k.val
      · rw [L_e_of_pos (n + m - 2 * a) k h0, L_e_of_pos n ⟨k, _⟩ h0]
        simp only [Option.map_some, Option.some.injEq]
        unfold cgMap; rw [dite_eq_left (by dsimp only; omega)]
      · rw [L_e_of_zero (n + m - 2 * a) k (by omega), L_e_of_zero n ⟨k, _⟩ (by dsimp only; omega)]; rfl
    · have e1 : cgMap n m h ⟨a, k⟩ = (⟨n - a, by omega⟩, ⟨k + 2 * a - n, by omega⟩) := by
        unfold cgMap; rw [dite_eq_right hk]
      rw [e1, ite_eq_right (by simp only [L]; omega)]
      dsimp only
      rw [L_e_of_pos (n + m - 2 * a) k (by omega),
        L_e_of_pos m ⟨k + 2 * a - n, _⟩ (by dsimp only; omega)]
      simp only [Option.map_some, Option.some.injEq]
      unfold cgMap
      split_ifs with h5 <;> dsimp only at h5 <;> simp only [Prod.mk.injEq, Fin.ext_iff] <;>
        first | omega | exact ⟨trivial, by omega⟩

/-- `L(n) ⊗ L(m) ≅ L(n+m) ⊕ L(n+m-2) ⊕ … ⊕ L(n-m)` for `m ≤ n`. The chapter cites this;
for representations of `sl(2; ℂ)` it is Soergel, Werkbank 25.1.3.8. -/
theorem clebschGordan (n m : ℕ) (h : m ≤ n) :
    Nonempty (NormalCrystal.StrictIso ((L n).tensor (L m))
      (NormalCrystal.sigma fun a : Fin (m + 1) => L (n + m - 2 * a))) :=
  ⟨(cgIso n m h).symm⟩

/-! ## Morphisms which may send elements to `0`, and the failure of self-duality -/

/-- The chapter's morphisms of crystals. TauCeti's `StrictHom` never sends an element to `0`, so
it cannot express `ev`; hence this new definition. -/
structure Mor {B B' : Type} (c : Crystal B) (d : Crystal B') where
  toFun : B → Option B'
  wt_eq {x y} : toFun x = some y → d.wt y = c.wt x
  ε_eq {x y} : toFun x = some y → d.ε α y = c.ε α x
  φ_eq {x y} : toFun x = some y → d.φ α y = c.φ α x
  map_e {x x' y y'} : toFun x = some y → c.e α x = some x' → toFun x' = some y' →
    d.e α y = some y'
  map_f {x x' y y'} : toFun x = some y → c.f α x = some x' → toFun x' = some y' →
    d.f α y = some y'

/-- `cas : L(0) → L(1) ⊗ L(1)`, hitting the isolated point `(highest) ⊗ (lowest)`. -/
def cas : Mor (L 0) ((L 1).tensor (L 1)) where
  toFun _ := some (0, 1)
  wt_eq {x y} h := by obtain rfl := Option.some.inj h; revert x; decide
  ε_eq {x y} h := by obtain rfl := Option.some.inj h; revert x; decide
  φ_eq {x y} h := by obtain rfl := Option.some.inj h; revert x; decide
  map_e {x x' y y'} _ h := by
    have h0 : ∀ z, (L 0).e α z = none := by decide
    simp [h0] at h
  map_f {x x' y y'} _ h := by
    have h0 : ∀ z, (L 0).f α z = none := by decide
    simp [h0] at h

/-- `ev : L(1) ⊗ L(1) → L(0)`, sending the isolated point to the point and the rest to `0`. -/
def ev : Mor ((L 1).tensor (L 1)) (L 0) where
  toFun x := if x = (0, 1) then some 0 else none
  wt_eq {x y} h := by revert x y; decide
  ε_eq {x y} h := by revert x y; decide
  φ_eq {x y} h := by revert x y; decide
  map_e {x x' y y'} := by revert x x' y y'; decide
  map_f {x x' y y'} := by revert x x' y y'; decide

/-- `cas` is the only nonzero morphism `L(0) → L(1) ⊗ L(1)`. -/
theorem cas_unique (g : Mor (L 0) ((L 1).tensor (L 1))) :
    g.toFun = (fun _ => none) ∨ g.toFun = cas.toFun := by
  cases h : g.toFun 0 with
  | none => left; funext x; rw [Fin.fin_one_eq_zero x, h]
  | some y =>
    right; funext x; rw [Fin.fin_one_eq_zero x, h]
    have h1 := g.wt_eq h; have h2 := g.ε_eq h
    revert h1 h2; clear h; revert y; decide

/-- `ev` is the only nonzero morphism `L(1) ⊗ L(1) → L(0)`. -/
theorem ev_unique (g : Mor ((L 1).tensor (L 1)) (L 0)) :
    g.toFun = (fun _ => none) ∨ g.toFun = ev.toFun := by
  have key : ∀ x, x ≠ (0, 1) → g.toFun x = none := by
    intro x hx
    cases h : g.toFun x with
    | none => rfl
    | some y =>
      have h1 := g.wt_eq h; have h2 := g.ε_eq h
      exfalso; revert h1 h2 hx; clear h; revert x y; decide
  cases h : g.toFun (0, 1) with
  | none => left; funext x; by_cases hx : x = (0, 1); exacts [hx ▸ h, key x hx]
  | some y =>
    right; funext x
    by_cases hx : x = (0, 1)
    · subst hx; rw [h, Fin.fin_one_eq_zero y]; rfl
    · rw [key x hx]; simp [ev, hx]

/-- `(id ⊗ ev)(cas ⊗ id) : L(1) → L(1)`, with the associator written out. -/
def zigzagLeft (x : Fin 2) : Option (Fin 2) :=
  (cas.toFun 0).bind fun p => (ev.toFun (p.2, x)).map fun _ => p.1

/-- `(ev ⊗ id)(id ⊗ cas) : L(1) → L(1)`, with the associator written out. -/
def zigzagRight (x : Fin 2) : Option (Fin 2) :=
  (cas.toFun 0).bind fun p => (ev.toFun (x, p.1)).map fun _ => p.2

/-- Lemma `not-dual`: both composites are the zero morphism, so neither is the identity. -/
theorem not_dual : (∀ x, zigzagLeft x = none) ∧ ∀ x, zigzagRight x = none := by
  decide

/-- `L(1)` is not its own dual: no morphisms `a : L(0) → L(1) ⊗ L(1)` and `b : L(1) ⊗ L(1) → L(0)`
form a *Starrheitsdatum* `(L(1), L(1), a, b)` (Soergel, Werkbank 18.3.5.5; the chapter's duality
equations). Already the first of the two equations, `(b ⊗ id)(id ⊗ a) = id`, is impossible. -/
theorem no_selfDuality (a : Mor (L 0) ((L 1).tensor (L 1))) (b : Mor ((L 1).tensor (L 1)) (L 0)) :
    ¬ ∀ x : Fin 2, ((a.toFun 0).bind fun p => (b.toFun (x, p.1)).map fun _ => p.2) = some x := by
  intro h
  have h0 := h 0
  rcases cas_unique a with ha | ha
  · simp [ha] at h0
  · rcases ev_unique b with hb | hb
    · rw [ha, hb] at h0; revert h0; decide
    · rw [ha, hb] at h0; revert h0; decide

end CrystalSL2
