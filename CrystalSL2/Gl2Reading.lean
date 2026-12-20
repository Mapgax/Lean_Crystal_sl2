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
* `gl_recursion`: the gl₂ recursion `F · S_{m+1} = S_{m+2} + D · S_m`, which keeps track of
  `a + b`, holds for the lifts of `Comp.odot` (`map_toComp_liftOdot`), for all `m` and all `X`.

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
    ((X.1 + 1 + m - j, (j : ℤ),
      X.2 + Comp.gain m X.1 (X.1 + m - 2 * j) + if X.1 + m - 2 * j ≤ -2 then 1 else 0) : GlVerma)

theorem mem_liftOdot {m : ℕ} {X : Comp} {v : GlVerma} (h : v ∈ liftOdot m X) :
    GlValid v ∧ v.1 + v.2.1 = X.1 + 1 + m := by
  simp only [liftOdot, Multiset.mem_map, Multiset.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨fun ht => ?_, by ring⟩
  simp only [glT] at ht
  have : X.1 + m - 2 * j ≤ -2 := by omega
  simp [this]

/-- **Forgetting `a + b` turns the lift back into `Comp.odot`.** -/
theorem map_toComp_liftOdot (m : ℕ) (X : Comp) : (liftOdot m X).map toComp = Comp.odot m X := by
  simp only [liftOdot, Comp.odot, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, toComp, glT]
  refine Prod.ext (by ring) ?_
  simp only
  by_cases h : X.1 + m - 2 * j ≤ -2
  · simp [h, show X.1 + 1 + m - j - j - 1 ≤ -2 by omega]
  · simp [h, show ¬ X.1 + 1 + m - j - j - 1 ≤ -2 by omega]

/-- `(toComp v, a + b)` determines a valid `v`. -/
def unCode (c : Comp × ℤ) : GlVerma :=
  ((c.2 + c.1.1 + 1) / 2, (c.2 - c.1.1 - 1) / 2, c.1.2 + if c.1.1 ≤ -2 then 1 else 0)

theorem unCode_code {v : GlVerma} (hv : GlValid v) : unCode (toComp v, v.1 + v.2.1) = v := by
  obtain ⟨a, b, e⟩ := v
  simp only [GlValid, glT] at hv
  simp only [unCode, toComp, glT]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (a + b + (a - b - 1) + 1) / 2 = a; omega
  · show (a + b - (a - b - 1) - 1) / 2 = b; omega
  show (e - if a - b - 1 ≤ -2 then 1 else 0) + (if a - b - 1 ≤ -2 then 1 else 0) = e
  by_cases h : a - b - 1 ≤ -2
  · have := hv h
    simp [h]
    omega
  · simp [h]

theorem eq_of_code {S T : Multiset GlVerma} (hS : ∀ v ∈ S, GlValid v) (hT : ∀ v ∈ T, GlValid v)
    (h : S.map (fun v => (toComp v, v.1 + v.2.1)) = T.map (fun v => (toComp v, v.1 + v.2.1))) :
    S = T := by
  have key : ∀ U : Multiset GlVerma, (∀ v ∈ U, GlValid v) →
      (U.map (fun v => (toComp v, v.1 + v.2.1))).map unCode = U := by
    intro U hU
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id U]
    exact Multiset.map_congr rfl fun v hv => unCode_code (hU v hv)
  rw [← key S hS, ← key T hT, h]

theorem map_code_of_sum {S : Multiset GlVerma} {σ : ℤ} (h : ∀ v ∈ S, v.1 + v.2.1 = σ) :
    S.map (fun v => (toComp v, v.1 + v.2.1)) = (S.map toComp).map (fun c => (c, σ)) := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun v hv => by simp [h v hv]

theorem mem_glF_sum {v w : GlVerma} (h : w ∈ glF v) : w.1 + w.2.1 = v.1 + v.2.1 + 1 := by
  unfold glF at h
  rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at h
  rcases h with rfl | rfl <;> simp only <;> ring

/-- **The gl₂ recursion `F S_{m+1} = S_{m+2} + D S_m`, for all `m`**, on the lifts of `Comp.odot`.
It keeps track of `a + b`, and reduces to `Comp.odotUnion_one_odot` because `(toComp v, a + b)`
determines `v`. -/
theorem gl_recursion (m : ℕ) (X : Comp) :
    (liftOdot (m + 1) X).bind glF = liftOdot (m + 2) X + (liftOdot m X).map glD := by
  have hv1 : ∀ v ∈ (liftOdot (m + 1) X).bind glF, GlValid v ∧ v.1 + v.2.1 = X.1 + m + 3 := by
    intro w hw
    obtain ⟨v, hv, hw⟩ := Multiset.mem_bind.1 hw
    obtain ⟨hva, hvs⟩ := mem_liftOdot hv
    refine ⟨GlValid.of_mem_glF hva hw, ?_⟩
    rw [mem_glF_sum hw, hvs]; push_cast; ring
  have hv2 : ∀ v ∈ liftOdot (m + 2) X + (liftOdot m X).map glD,
      GlValid v ∧ v.1 + v.2.1 = X.1 + m + 3 := by
    intro w hw
    rcases Multiset.mem_add.1 hw with hw | hw
    · obtain ⟨hva, hvs⟩ := mem_liftOdot hw
      exact ⟨hva, by rw [hvs]; push_cast; ring⟩
    · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw
      obtain ⟨hva, hvs⟩ := mem_liftOdot hv
      refine ⟨fun ht => hva (by simpa [glT, glD] using ht), ?_⟩
      simp only [glD]
      linear_combination hvs
  refine eq_of_code (fun v hv => (hv1 v hv).1) (fun v hv => (hv2 v hv).1) ?_
  rw [map_code_of_sum (fun v hv => (hv1 v hv).2), map_code_of_sum (fun v hv => (hv2 v hv).2)]
  congr 1
  rw [Multiset.map_bind, Multiset.map_add, Multiset.map_map, map_toComp_liftOdot,
    Multiset.bind_congr (g := fun v => Comp.odot 1 (toComp v))
      (fun v hv => toComp_glF v (mem_liftOdot hv).1),
    ← Multiset.bind_map, map_toComp_liftOdot]
  have : (toComp ∘ glD) = toComp := funext toComp_glD
  rw [this, map_toComp_liftOdot]
  exact Comp.odotUnion_one_odot m X

/-- **No relabelling repairs the literal algorithm.** For any injective relabelling `φ` of the labels
`(start, shift)`, the two sides of `HC.MonoidalAt 1 2 HC.zero` still differ. Every normalized
gl₂ rule satisfies this instance of `F S_2 = S_3 + D S_1` (`gl_recursion`), so none reproduces the
literal algorithm, whatever normalization is chosen. -/
theorem HC_not_monoidalAt_relabel {β : Type*} (φ : ℤ × ℕ → β) (hφ : Function.Injective φ) :
    (HC.odotSum (HC.cg 1 2) HC.zero).map (φ ∘ HC.label) ≠
      (HC.odotUnion 1 (HC.odot 2 HC.zero)).map (φ ∘ HC.label) := by
  intro h
  rw [← Multiset.map_map, ← Multiset.map_map] at h
  have h' := Multiset.map_injective hφ h
  exact absurd h' (by decide)

/-- **The literal algorithm, vertex by vertex.** For a chapter input (start `s ≥ -1`, no shifts), the
vertex `v` of the component `j` of `HC.odot` carries the shift of the corresponding component of
`Comp.odot` (equivalently, of the gl₂ reading) if its weight is at most `-1`, and no shift above.
So the two rules differ exactly on the vertices of weight `≥ 0` of the components that gain a shift. -/
theorem HC_component_shift (n j : ℕ) (s : ℤ) (hs : -1 ≤ s) (hj : j ≤ n) (v : ℕ) :
    (HC.component n ⟨s, fun _ => 0⟩ j).shift v =
      if s + n - 2 * j + v ≤ -1 then Comp.gain n s (s + n - 2 * j) else 0 := by
  unfold HC.component
  by_cases ht : s + n - 2 * j ≤ -1
  · have h1 : (HC.step1 n ⟨s, fun _ => 0⟩ j).start ≤ -1 := by simpa [HC.step1] using ht
    rw [ite_eq_left h1]
    simp only [HC.addShift, HC.step1, HC.wt, zero_add]
    rw [Comp.gain_lower n j s hs hj ht]
  · have h1 : ¬ (HC.step1 n ⟨s, fun _ => 0⟩ j).start ≤ -1 := by simpa [HC.step1] using ht
    rw [ite_eq_right h1, ite_eq_right (show ¬ s + n - 2 * j + v ≤ -1 by omega)]
    rfl

end CrystalSL2.Kashiwara
