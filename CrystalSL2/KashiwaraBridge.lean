import CrystalSL2.KashiwaraEmbedding

/-!
# From finite crystals to Kashiwara crystals, and the `+ρ` step

**The bridge.** `ofNormal` turns a finite `sl₂`-crystal (TauCeti's `NormalCrystal` over the root
datum `datum`) into a `KashiwaraCrystal` over the Cartan datum `D1`: same elements and operators,
`ε, φ` pushed from `ℕ` into `WithBot ℤ`. It sends `L n` to `Lk n` (`ofNormal_L`), tensor products to
tensor products (`ofNormal_tensor`: TauCeti's two tensor products use the same tie rule), and strict
isomorphisms to transports (`ofNormal_strictIso`). So Clebsch–Gordan carries over
(`Lk_tensor_Lk`).

**The `+ρ` step.** The chapter's `f̃` moves a vertex of an `HC`-string from `λ` to `λ + ρ`.
* It is not a crystal operator: on vertices with the chapter's weights, every crystal edge joins
  vertices two apart (`hc_f_eq_some`, from `no_rho_step`), and no weight-preserving map goes from
  one string to the next (`verma_wt_ne_succ`).
* On whole strings it is a crystal operation: `verma s ⊗ T_ρ ≅ verma (s + 1)` (`verma_tensor_rho`),
  and `verma (s + 1)` is the top string of `L(1) ⊗ verma s` (`tensor_verma_eq`, `n = 1`).
* On components it is the translation `Tup`: `L(1) ⊙ X = Tup X + Tdown X` (`odot_one_T`). Iterating
  `Tup` walks through the starts `s, s + 1, …` (`Tup_iterate_fst`), and `Tdown ∘ Tup`, `Tup ∘ Tdown`
  are the identity away from the wall and give `X ⊕ X⟨2⟩` at it (`middle_wall`, `middle_away`).
-/

namespace CrystalSL2.Kashiwara

open TauCeti Module

/-! ## The bridge -/

/-- A finite `sl₂`-crystal as a Kashiwara crystal. -/
def ofNormal {B : Type} (c : Crystal B) : KashiwaraCrystal D1 B where
  wt x := w (c.wt x 0)
  e _ := c.e α
  f _ := c.f α
  ε _ x := ((c.ε α x : ℤ) : WithBot ℤ)
  φ _ x := ((c.φ α x : ℤ) : WithBot ℤ)
  φ_eq_ε_add u x := by
    have h := c.φ_sub_ε α x
    rw [pairing_α] at h
    rw [pairing_w, ← WithBot.coe_add]; congr 1; omega
  f_eq_some_iff := c.f_eq_some_iff
  wt_of_e_eq_some {u x y} h := by
    rw [w_add_root, c.wt_of_e_eq_some h]
    simp only [root_α, Pi.add_apply, Pi.ofNat_apply]
  ε_of_e_eq_some {u x y} h := by
    have := c.ε_of_e_eq_some h
    rw [← WithBot.coe_one, ← WithBot.coe_add]; congr 1; omega
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

/-- **`Lk n` is `L n`**, seen as a Kashiwara crystal. -/
theorem ofNormal_L (n : ℕ) : ofNormal (L n) = Lk n := by
  refine KashiwaraCrystal.ext ?_ ?_ ?_ <;> rfl

/-- **The bridge respects tensor products.** Both tensor products put `ẽ` on the left factor on a
tie `φ(b₁) = ε(b₂)`, and `f̃` on the right one. -/
theorem ofNormal_tensor {B₁ B₂ : Type} (c : Crystal B₁) (d : Crystal B₂) :
    ofNormal (c.tensor d) = (ofNormal c).tensor (ofNormal d) := by
  refine KashiwaraCrystal.ext ?_ ?_ ?_
  · funext p
    rw [KashiwaraCrystal.tensor_wt]
    show w ((c.tensor d).wt p 0) = w (c.wt p.1 0) + w (d.wt p.2 0)
    rw [rule_wt c d p.1 p.2, Pi.add_apply, w_add]
  · funext u p
    rw [KashiwaraCrystal.tensor_e]
    show (c.tensor d).e α (p.1, p.2) = _
    rw [rule_e]
    by_cases h : d.ε α p.2 ≤ c.φ α p.1
    · rw [ite_eq_left (show c.φ α p.1 ≥ d.ε α p.2 from h),
        ite_eq_left (show (ofNormal d).ε u p.2 ≤ (ofNormal c).φ u p.1 from
          WithBot.coe_le_coe.2 (by exact_mod_cast h))]
      rfl
    · rw [ite_eq_right (show ¬ c.φ α p.1 ≥ d.ε α p.2 from h),
        ite_eq_right (show ¬ (ofNormal d).ε u p.2 ≤ (ofNormal c).φ u p.1 from
          fun h' => h (by exact_mod_cast WithBot.coe_le_coe.1 h'))]
      rfl
  · funext u p
    rw [KashiwaraCrystal.tensor_ε]
    show (((c.tensor d).ε α (p.1, p.2) : ℤ) : WithBot ℤ) = _
    rw [rule_ε]
    dsimp only [ofNormal]
    rw [pairing_w, ← WithBot.coe_add, ← WithBot.coe_max]
    congr 1

/-- **The bridge turns strict isomorphisms into transports.** -/
theorem ofNormal_strictIso {B B' : Type} {c : Crystal B} {d : Crystal B'}
    (ψ : NormalCrystal.StrictIso c d) : ofNormal d = (ofNormal c).transport ψ.toEquiv := by
  refine KashiwaraCrystal.ext ?_ ?_ ?_
  · funext y
    obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
    rw [KashiwaraCrystal.transport_wt, Equiv.symm_apply_apply]
    exact congrArg (fun v => w (v 0)) (ψ.wt_toFun x)
  · funext u y
    obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
    rw [KashiwaraCrystal.transport_e, Equiv.symm_apply_apply]
    exact ψ.e_toFun α x
  · funext u y
    obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
    rw [KashiwaraCrystal.transport_ε, Equiv.symm_apply_apply]
    exact congrArg (fun k : ℕ => ((k : ℤ) : WithBot ℤ)) (ψ.ε_apply α x)

/-- **Clebsch–Gordan for `Lk`**: `Lk n ⊗ Lk m` is the disjoint union of the `L (n + m - 2a)`,
transported along `cgMap`. -/
theorem Lk_tensor_Lk (n m : ℕ) (h : m ≤ n) :
    (Lk n).tensor (Lk m) = (ofNormal (NormalCrystal.sigma fun a : Fin (m + 1) =>
      L (n + m - 2 * a))).transport (cgIso n m h).toEquiv := by
  rw [← ofNormal_L, ← ofNormal_L, ← ofNormal_tensor, ofNormal_strictIso (cgIso n m h)]

/-! ## The `+ρ` step is not a crystal operator -/

/-- On vertices with the chapter's weights `λ, λ + ρ, λ + 2ρ, …`, every crystal edge `f̃ j = k`
goes two vertices down: `k + 2 = j`. So `f̃ j = j + 1` is impossible. -/
theorem hc_f_eq_some (X : HC) (c : KashiwaraCrystal D1 ℕ) (hc : ∀ i, c.wt i = w (X.wt i))
    {j k : ℕ} (h : c.f () j = some k) : k + 2 = j := by
  have := c.wt_of_f_eq_some h
  rw [hc, hc, root_eq, eq_sub_iff_add_eq, w_add] at this
  have := w_injective this
  simp only [HC.wt] at this
  omega

/-- **No crystal structure makes the chapter's string a string.** -/
theorem hc_not_string (X : HC) (c : KashiwaraCrystal D1 ℕ) (hc : ∀ i, c.wt i = w (X.wt i))
    (i : ℕ) : c.f () i ≠ some (i + 1) ∧ c.e () i ≠ some (i + 1) := by
  refine ⟨fun h => by have := hc_f_eq_some X c hc h; omega, fun h => ?_⟩
  have := hc_f_eq_some X c hc (c.f_eq_some_iff.2 h)
  omega

/-- The weights of `verma s` and `verma (s + 1)` have different parity, so no map between them
preserves weights; in particular there is no strict morphism. -/
theorem verma_wt_ne_succ (s : ℤ) (j k : ℕ) : (verma (s + 1)).wt j ≠ (verma s).wt k := by
  rw [verma_wt, verma_wt]
  intro h
  have := w_injective h
  omega

/-! ## The `+ρ` step on whole strings -/

/-- **`verma s ⊗ T_ρ ≅ verma (s + 1)`**: tensoring with the one-element crystal of weight `ρ`
moves the whole string up by `ρ`. -/
theorem verma_tensor_rho (s : ℤ) :
    (verma s).tensor (KashiwaraCrystal.ofWeight D1 (w 1)) =
      (verma (s + 1)).transport (Equiv.prodPUnit ℕ).symm := by
  refine KashiwaraCrystal.ext ?_ ?_ ?_
  · funext p
    rw [KashiwaraCrystal.tensor_wt, KashiwaraCrystal.transport_wt, KashiwaraCrystal.ofWeight_wt,
      verma_wt, verma_wt, w_add]
    congr 1
    simp only [Equiv.symm_symm, Equiv.prodPUnit_apply]
    ring
  · funext u p
    rw [KashiwaraCrystal.tensor_ofWeight_e, KashiwaraCrystal.transport_e]
    simp only [Equiv.symm_symm, Equiv.prodPUnit_apply, verma_e]
    split_ifs <;> rfl
  · funext u p
    rw [KashiwaraCrystal.tensor_ofWeight_ε, KashiwaraCrystal.transport_ε]
    simp only [Equiv.symm_symm, Equiv.prodPUnit_apply, verma_ε]

end CrystalSL2.Kashiwara

/-! ## Translation on components -/

namespace CrystalSL2.Kashiwara

/-- Translation up: the upper component of `L(1) ⊙ X`, with the shift `⟨2⟩` when it crosses
the wall from `-2` to `-1`. -/
def Tup (X : Comp) : Comp := (X.1 + 1, X.2 + if X.1 = -2 then 2 else 0)

/-- Translation down: the lower component of `L(1) ⊙ X`. -/
def Tdown (X : Comp) : Comp := (X.1 - 1, X.2)

/-- **`L(1) ⊙ X = Tup X ⊔ Tdown X`.** -/
theorem odot_one_T (X : Comp) : Comp.odot 1 X = {Tup X} + {Tdown X} := Comp.odot_one X.1 X.2

theorem odot_one_odot_one (X : Comp) : Comp.odotUnion 1 (Comp.odot 1 X) =
    {Tup (Tup X)} + {Tdown (Tup X)} + ({Tup (Tdown X)} + {Tdown (Tdown X)}) := by
  rw [Comp.odotUnion, odot_one_T, Multiset.add_bind, Multiset.singleton_bind, Multiset.singleton_bind,
    odot_one_T, odot_one_T]

/-- Iterating `Tup` walks along the starts `s, s + 1, s + 2, …`, the chapter's vertices. -/
theorem Tup_iterate_fst (X : Comp) (i : ℕ) : (Tup^[i] X).1 = X.1 + i := by
  induction i generalizing X with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih]; simp only [Tup]; push_cast; ring

/-- **Away from the wall**, going up and down again is the identity. -/
theorem middle_away (X : Comp) (h1 : X.1 ≠ -1) (h2 : X.1 ≠ -2) :
    Tdown (Tup X) = X ∧ Tup (Tdown X) = X := by
  obtain ⟨s, a⟩ := X
  simp only at h1 h2
  simp only [Tup, Tdown, Prod.mk.injEq]
  refine ⟨⟨by ring, by simp [h2]⟩, ⟨by ring, ?_⟩⟩
  have : s - 1 ≠ -2 := by omega
  simp [this]

/-- **At the wall**, the two middle components of `L(1) ⊙ L(1) ⊙ X` are `X` and `X⟨2⟩`: the shape
`Θ² = Θ ⊕ Θ⟨2⟩` of wall-crossing. -/
theorem middle_wall (X : Comp) (h : X.1 = -1 ∨ X.1 = -2) :
    {Tdown (Tup X)} + {Tup (Tdown X)} = ({X} + {(X.1, X.2 + 2)} : Multiset Comp) := by
  obtain ⟨s, a⟩ := X
  simp only at h
  rcases h with rfl | rfl
  · simp only [Tup, Tdown]; norm_num
  · rw [add_comm]; simp only [Tup, Tdown]; norm_num

end CrystalSL2.Kashiwara
