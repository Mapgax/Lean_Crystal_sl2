/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Basic

/-!
# Partial morphisms of normal crystals

Fix a root datum `P` with a base `b`. Kashiwara's morphisms of crystals are maps
`B ⊔ {0} → B' ⊔ {0}` fixing `0`. They preserve weights and string lengths where the image is not
`0`, and they commute with a root operator wherever the images of an element and of its neighbour
are both not `0`. This file defines them for normal crystals, as maps `B → Option B'` with `none`
in the role of `0`.

`TauCeti.NormalCrystal.StrictHom` is the special case in which no element is sent to `0`. That
excludes, for example, the projection of a tensor product onto one of its components.

As for strict morphisms, part of the usual definition is redundant for normal crystals and is
proved here instead of being assumed: the string lengths `φ i` are preserved because weights and
the `ε i` are, and compatibility with the `f i` follows from compatibility with the `e i`.

## Main definitions

* `TauCeti.NormalCrystal.PartialHom`: partial morphisms of normal crystals.
* `TauCeti.NormalCrystal.PartialHom.id`, `TauCeti.NormalCrystal.PartialHom.comp`: identities and
  composition.
* `TauCeti.NormalCrystal.StrictHom.toPartialHom`: a strict morphism as a partial morphism.

## Main results

* `TauCeti.NormalCrystal.PartialHom.φ_of_eq_some`, `TauCeti.NormalCrystal.PartialHom.f_of_eq_some`:
  partial morphisms preserve the string lengths `φ i` and commute with the lowering operators.
* `TauCeti.NormalCrystal.PartialHom.id_comp`, `TauCeti.NormalCrystal.PartialHom.comp_id`,
  `TauCeti.NormalCrystal.PartialHom.comp_assoc`: the category laws.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

namespace TauCeti

namespace NormalCrystal

variable {ι X Y B B' B'' B''' : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base}

/-- A **partial morphism** of normal crystals: a map `B → Option B'`, where `none` stands for
Kashiwara's `0`, which preserves weights and the string lengths `ε i` where it is defined, and
commutes with `e i` wherever it is defined on both an element and its image under `e i`.

It also preserves `φ i` and commutes with the lowering operators in the same sense
(`TauCeti.NormalCrystal.PartialHom.φ_of_eq_some`, `TauCeti.NormalCrystal.PartialHom.f_of_eq_some`).
The map need not be *strict*: `e i` may be nonzero on the image of an element `x` although the
image of `e i x` is `0`. -/
structure PartialHom (c : NormalCrystal P b B) (d : NormalCrystal P b B') where
  /-- The underlying map, with `none` for Kashiwara's `0`. -/
  toFun : B → Option B'
  /-- A partial morphism preserves weights where it is defined. -/
  wt_of_toFun_eq_some {x : B} {y : B'} : toFun x = some y → d.wt y = c.wt x
  /-- A partial morphism preserves the string lengths `ε i` where it is defined. -/
  ε_of_toFun_eq_some {i : b.support} {x : B} {y : B'} : toFun x = some y → d.ε i y = c.ε i x
  /-- A partial morphism commutes with `e i` where both images are defined. -/
  e_of_toFun_eq_some {i : b.support} {x x' : B} {y y' : B'} :
    toFun x = some y → c.e i x = some x' → toFun x' = some y' → d.e i y = some y'

namespace PartialHom

variable {c : NormalCrystal P b B} {d : NormalCrystal P b B'} {d' : NormalCrystal P b B''}

instance : FunLike (PartialHom c d) B (Option B') where
  coe := toFun
  coe_injective ψ χ h := by cases ψ; cases χ; congr

@[simp]
theorem toFun_eq_coe (ψ : PartialHom c d) : ψ.toFun = ψ := (rfl)

@[simp]
theorem coe_mk (g : B → Option B') (hwt hε he) :
    ⇑(⟨g, hwt, hε, he⟩ : PartialHom c d) = g := (rfl)

/-- Partial morphisms are equal if their underlying maps agree. -/
@[ext]
theorem ext {ψ χ : PartialHom c d} (h : ∀ x, ψ x = χ x) : ψ = χ :=
  DFunLike.ext _ _ h

variable (ψ : PartialHom c d) {i : b.support} {x x' : B} {y y' : B'}

/-- A partial morphism preserves weights where it is defined. -/
theorem wt_of_eq_some (h : ψ x = some y) : d.wt y = c.wt x := ψ.wt_of_toFun_eq_some h

/-- A partial morphism preserves the string lengths `ε i` where it is defined. -/
theorem ε_of_eq_some (h : ψ x = some y) : d.ε i y = c.ε i x := ψ.ε_of_toFun_eq_some h

/-- A partial morphism preserves the string lengths `φ i` where it is defined. -/
theorem φ_of_eq_some (h : ψ x = some y) : d.φ i y = c.φ i x := by
  have hc := c.φ_sub_ε i x
  have hd := d.φ_sub_ε i y
  rw [ψ.wt_of_eq_some h, ψ.ε_of_eq_some h] at hd
  omega

/-- A partial morphism commutes with the raising operators where both images are defined. -/
theorem e_of_eq_some (h : ψ x = some y) (he : c.e i x = some x') (h' : ψ x' = some y') :
    d.e i y = some y' := ψ.e_of_toFun_eq_some h he h'

/-- A partial morphism commutes with the lowering operators where both images are defined. -/
theorem f_of_eq_some (h : ψ x = some y) (hf : c.f i x = some x') (h' : ψ x' = some y') :
    d.f i y = some y' :=
  d.f_eq_some_iff.2 (ψ.e_of_eq_some h' (c.f_eq_some_iff.1 hf) h)

/-! ### The zero morphism -/

/-- The zero morphism sends every element to Kashiwara's `0`. -/
instance : Zero (PartialHom c d) where
  zero :=
    { toFun _ := none
      wt_of_toFun_eq_some h := by simp at h
      ε_of_toFun_eq_some h := by simp at h
      e_of_toFun_eq_some h := by simp at h }

@[simp]
theorem zero_apply (x : B) : (0 : PartialHom c d) x = none := (rfl)

/-! ### Identities and composition -/

variable (c) in
/-- The identity partial morphism. -/
def id : PartialHom c c where
  toFun := some
  wt_of_toFun_eq_some h := by cases h; rfl
  ε_of_toFun_eq_some h := by cases h; rfl
  e_of_toFun_eq_some h he h' := by cases h; cases h'; exact he

@[simp]
theorem id_apply (x : B) : PartialHom.id c x = some x := (rfl)

/-- Composition of partial morphisms: `χ.comp ψ` is defined on `x` when `ψ` is defined on `x` and
`χ` on the image. -/
def comp (χ : PartialHom d d') (ψ : PartialHom c d) : PartialHom c d' where
  toFun x := (ψ x).bind χ
  wt_of_toFun_eq_some h := by
    obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.1 h
    rw [χ.wt_of_eq_some hz, ψ.wt_of_eq_some hy]
  ε_of_toFun_eq_some h := by
    obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.1 h
    rw [χ.ε_of_eq_some hz, ψ.ε_of_eq_some hy]
  e_of_toFun_eq_some h he h' := by
    obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y', hy', hz'⟩ := Option.bind_eq_some_iff.1 h'
    exact χ.e_of_eq_some hz (ψ.e_of_eq_some hy he hy') hz'

@[simp]
theorem comp_apply (χ : PartialHom d d') (x : B) : χ.comp ψ x = (ψ x).bind χ := (rfl)

@[simp]
theorem comp_id : ψ.comp (PartialHom.id c) = ψ := by ext1 x; simp

@[simp]
theorem id_comp : (PartialHom.id d).comp ψ = ψ := by
  ext1 x
  cases h : ψ x <;> simp [h]

/-- Composition of partial morphisms is associative. -/
theorem comp_assoc {d'' : NormalCrystal P b B'''} (θ : PartialHom d' d'') (χ : PartialHom d d') :
    (θ.comp χ).comp ψ = θ.comp (χ.comp ψ) := by
  ext1 x
  cases h : ψ x <;> simp [h]

@[simp]
theorem comp_zero (χ : PartialHom d d') : χ.comp (0 : PartialHom c d) = 0 := by ext1 x; simp

@[simp]
theorem zero_comp : (0 : PartialHom d d').comp ψ = 0 := by
  ext1 x
  cases h : ψ x <;> simp [h]

end PartialHom

/-! ### Strict morphisms as partial morphisms -/

namespace StrictHom

variable {c : NormalCrystal P b B} {d : NormalCrystal P b B'} {d' : NormalCrystal P b B''}

/-- A strict morphism, regarded as a partial morphism which sends no element to `0`. -/
def toPartialHom (ψ : StrictHom c d) : PartialHom c d where
  toFun x := some (ψ x)
  wt_of_toFun_eq_some h := by cases h; simp
  ε_of_toFun_eq_some h := by cases h; simp
  e_of_toFun_eq_some h he h' := by cases h; cases h'; simp [he]

@[simp]
theorem toPartialHom_apply (ψ : StrictHom c d) (x : B) : ψ.toPartialHom x = some (ψ x) := (rfl)

/-- A strict morphism is determined by its partial morphism. -/
theorem toPartialHom_injective :
    Function.Injective (toPartialHom : StrictHom c d → PartialHom c d) := fun ψ χ h ↦
  StrictHom.ext fun x ↦ by simpa using DFunLike.congr_fun h x

@[simp]
theorem toPartialHom_id : (StrictHom.id c).toPartialHom = PartialHom.id c := by ext1 x; simp

@[simp]
theorem toPartialHom_comp (χ : StrictHom d d') (ψ : StrictHom c d) :
    (χ.comp ψ).toPartialHom = χ.toPartialHom.comp ψ.toPartialHom := by ext1 x; simp

end StrictHom

end NormalCrystal

end TauCeti
