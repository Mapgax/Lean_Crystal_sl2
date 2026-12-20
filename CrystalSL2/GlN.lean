import CrystalSL2.Gl2Reading

/-!
# Prototype: the iterated quantum coproduct on `V_∞^{⊗n}`

`V_∞` has the basis `v_a`, `a ∈ ℤ`. For `U_q(gl_∞)` let `fᵢ v_i = v_{i+1}` and
`Kᵢ v_a = q^{δ_{a,i} - δ_{a,i+1}} v_a`, with `Δ fᵢ = fᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ fᵢ`. The iterated coproduct
is `Δ^{(n-1)} fᵢ = ∑ₖ 1 ⊗ ⋯ ⊗ 1 ⊗ fᵢ ⊗ Kᵢ⁻¹ ⊗ ⋯ ⊗ Kᵢ⁻¹` (`fᵢ` in position `k`). Summed over `i`,
`f = ∑ fᵢ` sends `q^e v_{a₀} ⊗ ⋯ ⊗ v_{a_{n-1}}` to the sum over `k` of the vector with `aₖ`
raised by one, times `q^{e + qexp a k}`; `qexp a k` counts the later entries equal to `aₖ + 1`
minus those equal to `aₖ`.

* `coprodF_two`: for `n = 2` this is the raw gl₂ step.
* `glF_eq_coprodF`: `Gl2Reading.glF` is that step, times `q` on the steps that leave the wall
  `a = b`. This derives `glF` from the coproduct; before, that link was prose.
* `wall_two`, `wall_three`: on the deepest wall `v_a^{⊗n}`, `fⁿ` reaches `v_{a+1}^{⊗n}` with
  coefficient `[n]_q!`: `[2] = q⁻¹ + q`, and `[3]! = [2][3] = q⁻³ + 2q⁻¹ + 2q + q³`. Checked by
  `decide` for `a ∈ {-2, …, 2}`.

A vector with coefficients is a multiset of pairs (basis vector, exponent of `q`); all
coefficients are natural numbers, which is all `f` produces.
-/

namespace CrystalSL2.GlN

/-- A basis vector of `V_∞^{⊗n}` with a power of `q`. -/
abbrev Vec (n : ℕ) := (Fin n → ℤ) × ℤ

/-- The exponent of `q` from the factors `Kᵢ⁻¹` to the right of position `k`. -/
def qexp {n : ℕ} (a : Fin n → ℤ) (k : Fin n) : ℤ :=
  ∑ l : Fin n, if k < l then (if a l = a k + 1 then 1 else 0) - (if a l = a k then 1 else 0) else 0

/-- `f = ∑ fᵢ` acting through the iterated coproduct. -/
def coprodF {n : ℕ} (x : Vec n) : Multiset (Vec n) :=
  ((List.finRange n).map fun k =>
    (Function.update x.1 k (x.1 k + 1), x.2 + qexp x.1 k) : List (Vec n))

/-- `f` on a combination of basis vectors. -/
def coprodFs {n : ℕ} (S : Multiset (Vec n)) : Multiset (Vec n) := S.bind coprodF

/-- The pair `(a, b)` as a vector of `V_∞^{⊗2}`. -/
def two (a b : ℤ) : Fin 2 → ℤ := ![a, b]

/-- **For `n = 2`, the iterated coproduct is the raw gl₂ step**: `f_a ⊗ K⁻¹` picks up
`q^{[b = a+1] - [b = a]}`, and `1 ⊗ f_b` nothing. -/
theorem coprodF_two (a b e : ℤ) :
    coprodF (two a b, e) =
      {(two (a + 1) b, e + ((if b = a + 1 then 1 else 0) - (if b = a then 1 else 0)))} +
        {(two a (b + 1), e)} := by
  have h0 : Function.update ![a, b] 0 (a + 1) = ![a + 1, b] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![a, b] 1 (b + 1) = ![a, b + 1] := by
    funext i; fin_cases i <;> rfl
  simp only [coprodF, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, qexp,
    Fin.sum_univ_two, two]
  simp [h0, h1]
  rfl

/-- **`glF` is the coproduct, normalized on the wall.** Each step of `glF` is the corresponding
step of `coprodF`, with one extra `q` when it leaves the wall `a = b` (the translation out of the
wall, `notes/gl2_reading.md`). -/
theorem glF_eq_coprodF (a b : ℤ) (e : ℕ) :
    (Kashiwara.glF (a, b, e)).map (fun w => (two w.1 w.2.1, (w.2.2 : ℤ))) =
      (coprodF (two a b, (e : ℤ))).map fun x => (x.1, x.2 + if a = b then 1 else 0) := by
  rw [coprodF_two]
  simp only [Kashiwara.glF, Multiset.map_add, Multiset.map_singleton]
  refine congrArg₂ (· + ·) (congrArg _ (Prod.ext rfl ?_)) (congrArg _ (Prod.ext rfl ?_))
  · simp only
    by_cases h1 : b = a + 1
    · simp [h1]
    · by_cases h2 : a = b
      · subst h2; simp
      · simp [h1, h2, show ¬ b = a by omega]
  · simp only
    split_ifs <;> simp

/-- The exponents of `q` with which `fⁿ` sends `v_a^{⊗n}` to `v_{a+1}^{⊗n}`. -/
def wallCoeff (n : ℕ) (a : ℤ) : Multiset ℤ :=
  (((coprodFs (n := n))^[n] {((fun _ => a), 0)}).filter fun x : Vec n => x.1 = fun _ => a + 1).map
    Prod.snd

/-- **sl₂ wall**: `f²` on `v_a ⊗ v_a` gives `[2] v_{a+1} ⊗ v_{a+1}`, `[2] = q⁻¹ + q`. -/
theorem wall_two : ∀ i ∈ List.range 5, wallCoeff 2 ((i : ℤ) - 2) = {-1, 1} := by
  decide

/-- **gl₃ wall**: `f³` on `v_a^{⊗3}` gives `[3]! = [2][3] = q⁻³ + 2q⁻¹ + 2q + q³` times
`v_{a+1}^{⊗3}`. -/
theorem wall_three : ∀ i ∈ List.range 5, wallCoeff 3 ((i : ℤ) - 2) = {-3, -1, -1, 1, 1, 3} := by
  decide

end CrystalSL2.GlN
