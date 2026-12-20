import CrystalSL2.SlInfty

/-!
# The gl₂ reading of the corrected rule

A gl₂ Verma module `M(a, b)` with grading shift `q^e` is the triple `(a, b, e)`: the vector
`q^e v_a ⊗ v_b` of `V_∞ ⊗ V_∞`. Its sl₂ label is `t = a - b - 1`; the wall `t = -1` is `a = b`.

`glF` is `L(1) ⊗ − = V ⊗ −` acting through the quantum coproduct `Δ f = f ⊗ K⁻¹ + 1 ⊗ f` of
`f = ∑ fᵢ`, normalized so that the lower strings (`t ≤ -2`) carry `⟨1⟩` and the translation out of
the wall carries `⟨1⟩`. After this normalization `f_a ⊗ 1` gains `q` exactly when it enters the
wall and `1 ⊗ f_b` exactly when it leaves the wall downwards. `glD` is the determinant `Λ²V`.

* `toComp_glF`: forgetting `a + b` turns `glF` into `Comp.odot 1`, shifts included.
* `toComp_glD`: the determinant is invisible to sl₂.
* `glOdot_check`: the gl₂ recursion `F · S_{m+1} = S_{m+2} + D · S_m`, which keeps track of `a + b`,
  holds for the lifts of `Comp.odot`, checked by `decide` for `m ≤ 3` and starts `-4, …, 4`.

So `Comp.odot` is the gl₂ action, and `Comp.monoidalAt` is the statement that `L(n) ⊗ −` acts
through the representation ring of gl₂ (Clebsch–Gordan), which is how it is proved
(`Comp.odotUnion_one_odot`).
-/

namespace CrystalSL2.Kashiwara

/-- A graded gl₂ Verma module `q^e M(a, b)`. -/
abbrev GlVerma := ℤ × ℤ × ℕ

/-- `L(1) ⊗ −` through the normalized quantum coproduct. -/
def glF (v : GlVerma) : Multiset GlVerma :=
  {(v.1 + 1, v.2.1, v.2.2 + if v.2.1 = v.1 + 1 then 1 else 0)} +
    {(v.1, v.2.1 + 1, v.2.2 + if v.1 = v.2.1 then 1 else 0)}

/-- The determinant. -/
def glD (v : GlVerma) : GlVerma := (v.1 + 1, v.2.1 + 1, v.2.2)

/-- The sl₂ label. -/
def glT (v : GlVerma) : ℤ := v.1 - v.2.1 - 1

/-- Forget `a + b`, and undo the normalization of the lower strings. -/
def toComp (v : GlVerma) : Comp := (glT v, v.2.2 - if glT v ≤ -2 then 1 else 0)

/-- The lower strings carry at least `⟨1⟩`. -/
def GlValid (v : GlVerma) : Prop := glT v ≤ -2 → 1 ≤ v.2.2

theorem toComp_glD (v : GlVerma) : toComp (glD v) = toComp v := by
  simp only [toComp, glD, glT]
  congr 1 <;> ring_nf

/-- **The gl₂ step is `Comp.odot 1`.** -/
theorem toComp_glF (v : GlVerma) (hv : GlValid v) :
    (glF v).map toComp = Comp.odot 1 (toComp v) := by
  obtain ⟨a, b, e⟩ := v
  simp only [GlValid, glT] at hv
  rw [odot_one_T]
  simp only [glF, toComp, glT, Multiset.map_add, Multiset.map_singleton, Tup, Tdown]
  congr 2
  · refine Prod.ext (by ring) ?_
    simp only
    rcases lt_trichotomy (a - b - 1) (-2) with h | h | h
    · have := hv h.le
      simp [show b ≠ a + 1 by omega, show a + 1 - b - 1 ≤ -2 by omega, h.le, h.ne]
    · have := hv h.le
      simp [show b = a + 1 by omega]
      omega
    · simp [show b ≠ a + 1 by omega, show ¬ a + 1 - b - 1 ≤ -2 by omega,
        show ¬ a - b - 1 ≤ -2 by omega, h.ne']
  · refine Prod.ext (by ring) ?_
    simp only
    by_cases h1 : a = b
    · subst h1
      simp
    · by_cases h2 : a - b - 1 ≤ -2
      · simp [h1, h2, show a - (b + 1) - 1 ≤ -2 by omega]
      · by_cases h3 : a - (b + 1) - 1 ≤ -2
        · omega
        · simp [h1, h2, h3]

/-- `glF` keeps validity. -/
theorem GlValid.of_mem_glF {v w : GlVerma} (hv : GlValid v) (hw : w ∈ glF v) : GlValid w := by
  obtain ⟨a, b, e⟩ := v
  unfold glF at hw
  rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at hw
  unfold GlValid glT at hv ⊢
  rcases hw with rfl | rfl <;> simp only [] at * <;> split_ifs at * <;> omega

/-- The lift of the component `j` of `L(m) ⊙ X`, for `X` with start `s` lifted to `(s + 1, 0)`. -/
def liftOdot (m : ℕ) (X : Comp) : Multiset GlVerma :=
  (Multiset.range (m + 1)).map fun j : ℕ =>
    let t := X.1 + m - 2 * j
    ((X.1 + 1 + m - j, (j : ℤ), (X.2 + Comp.gain m X.1 t) + (if t ≤ -2 then 1 else 0) -
      (if X.1 ≤ -2 then 1 else 0)) : GlVerma)

/-- **The gl₂ recursion `F S_{m+1} = S_{m+2} + D S_m`**, which also sees `a + b`, holds for the
lifts of `Comp.odot`: checked for `m ≤ 3` and starts `-4, …, 4`. -/
theorem glOdot_check : ∀ m ∈ List.range 4, ∀ s ∈ List.range 9,
    (liftOdot (m + 1) ((s : ℤ) - 4, 0)).bind glF =
      liftOdot (m + 2) ((s : ℤ) - 4, 0) + (liftOdot m ((s : ℤ) - 4, 0)).map glD := by
  decide

end CrystalSL2.Kashiwara
