import CrystalSL2.Finite

/-!
# The crystalline tensor algorithm `⊙` (chapter `kristal_tensor.tex`, Def. `produkt001`)

DRAFT FOR REVIEW. This is the chapter's algorithm itself: it tensors a finite crystal `L(n)` with a
one-sided infinite Harish-Chandra crystal carrying formal shifts `<a>`. TauCeti has no such
crystals, so `HC` below is a new definition.

Weights are integers in units of `ρ`; the wall `-ρ` is `-1`. A component is a string of vertices
`start, start + 1, start + 2, …`, where `f̃` moves one step up.

Readings chosen where the chapter is ambiguous (see `notes/chapter_outline.md`, part 3):
* the crystal with parameter `m` starts at the weight `(m - 1)ρ`;
* step 2 applies to components *starting at or below* `-ρ`, which is what the chapter's own example
  `L(2) ⊙ HC_{0,0}` needs;
* the loop runs from `j = n` (lowest start) to smaller `j` (higher starts).
-/

namespace CrystalSL2

/-! ## Harish-Chandra crystals -/

/-- The crystal `HC_{ā,m}`: `start = m - 1`, and `shift i` is the formal shift `aᵢ` of the `i`-th
vertex, the one of weight `start + i`. The chapter's tuple `(a₀, …, a_N)` is extended by `0`. -/
@[ext]
structure HC where
  start : ℤ
  shift : ℕ → ℕ

namespace HC

/-- Side conditions of the chapter: all shifts are even and only finitely many are nonzero. -/
structure Valid (X : HC) : Prop where
  even (i : ℕ) : Even (X.shift i)
  finite : ∃ N, ∀ i, N < i → X.shift i = 0

/-- `HC_{0,0}`: start at `-ρ`, no shifts. -/
def zero : HC := ⟨-1, fun _ => 0⟩

/-- Weight of the `i`-th vertex. -/
def wt (X : HC) (i : ℕ) : ℤ := X.start + i

/-! ## The algorithm -/

/-- **Step 1.** The `n + 1` displaced copies of `X`. The copy `j` starts at `start + n - 2j`, so
`j = 0` is the leftmost (highest) and `j = n` the rightmost (lowest) one. -/
def step1 (n : ℕ) (X : HC) (j : ℕ) : HC := ⟨X.start + n - 2 * j, X.shift⟩

/-- **Steps 2(B) and 2(C).** Add the shift `<s>` to every vertex of weight at most `-ρ`, and
record it in the tuple of shifts. -/
def addShift (s : ℕ) (X : HC) : HC :=
  ⟨X.start, fun i => if X.wt i ≤ -1 then X.shift i + s else X.shift i⟩

/-- **Step 2, the loop (A)–(D)** on a family of components. `loop n j F` treats the component `j`:
* (A) it is the lowest one not yet treated; stop if it starts above `-ρ`;
* (B), (C) add `<2(n - j)>` to its vertices at or below `-ρ`;
* (D) go on with the next higher component `j - 1`. -/
def loop (n : ℕ) : ℕ → (ℕ → HC) → (ℕ → HC)
  | 0, F => if (F 0).start ≤ -1 then Function.update F 0 (addShift (2 * n) (F 0)) else F
  | j + 1, F =>
    if (F (j + 1)).start ≤ -1 then
      loop n j (Function.update F (j + 1) (addShift (2 * (n - (j + 1))) (F (j + 1))))
    else F

/-- **Steps 1–4.** `L(n) ⊙ X`, the disjoint union of the `n + 1` components. **Step 3** (components
starting above `-ρ` stay unchanged) holds because the loop stops there. -/
def odot (n : ℕ) (X : HC) : Multiset HC :=
  (Multiset.range (n + 1)).map (loop n n (step1 n X))

/-- `L(n) ⊙ –` on disjoint unions, component by component. -/
def odotUnion (n : ℕ) (S : Multiset HC) : Multiset HC := S.bind (odot n)

/-- `E ⊙ X` for `E = ⨁ L(nᵢ)`, given by the multiset of the `nᵢ`. -/
def odotSum (E : Multiset ℕ) (X : HC) : Multiset HC := E.bind fun n => odot n X

/-- The irreducible components of `L(n) ⊗ L(m)` (Clebsch–Gordan, for all `n, m`). -/
def cg (n m : ℕ) : Multiset ℕ := (Multiset.range (min n m + 1)).map fun a => n + m - 2 * a

/-! ## Closed form of the loop -/

/-- The component `j` of `L(n) ⊙ X`, without a loop. -/
def component (n : ℕ) (X : HC) (j : ℕ) : HC :=
  if (step1 n X j).start ≤ -1 then addShift (2 * (n - j)) (step1 n X j) else step1 n X j

theorem loop_of_lt (n : ℕ) (j k : ℕ) (F : ℕ → HC) (h : j < k) : loop n j F k = F k := by
  induction j generalizing F with
  | zero => unfold loop; split_ifs <;> simp [Function.update_of_ne (Nat.ne_of_gt h)]
  | succ j ih =>
    unfold loop; split_ifs
    · rw [ih _ (by omega), Function.update_of_ne (by omega)]
    · rfl

theorem loop_eq (n : ℕ) (X : HC) (j : ℕ) (F : ℕ → HC) (hF : ∀ k ≤ j, F k = step1 n X k) :
    ∀ k ≤ j, loop n j F k = component n X k := by
  induction j generalizing F with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    unfold loop component; rw [hF 0 le_rfl]; split_ifs <;> simp [hF 0 le_rfl]
  | succ j ih =>
    intro k hk
    unfold loop
    split_ifs with h
    · rcases Nat.lt_or_ge j k with hjk | hjk
      · obtain rfl : k = j + 1 := by omega
        rw [loop_of_lt n j _ _ hjk, Function.update_self]
        rw [hF _ le_rfl] at h ⊢
        simp [component, h]
      · refine ih _ (fun i hi => ?_) k hjk
        rw [Function.update_of_ne (by omega), hF i (by omega)]
    · rw [hF _ le_rfl] at h
      rw [hF k hk, component, ite_eq_right]
      simp only [step1] at h ⊢; push_cast at h; omega

/-- The loop computes the closed form. In particular the order of treatment does not matter. -/
theorem odot_eq (n : ℕ) (X : HC) : odot n X = (Multiset.range (n + 1)).map (component n X) :=
  Multiset.map_congr rfl fun k hk =>
    loop_eq n X n _ (fun _ _ => rfl) k (Nat.lt_succ_iff.1 (Multiset.mem_range.1 hk))

/-- The algorithm stays inside the crystals allowed by the chapter: even shifts, finitely many
nonzero. (The bound `N` can grow, see the outline.) -/
theorem Valid.component {X : HC} (hX : X.Valid) (n j : ℕ) : (component n X j).Valid := by
  have h1 : (step1 n X j).Valid := ⟨hX.even, hX.finite⟩
  unfold HC.component
  split_ifs
  · refine ⟨fun i => ?_, ?_⟩
    · simp only [addShift]
      split_ifs
      · exact (h1.even i).add (even_two_mul _)
      · exact h1.even i
    · obtain ⟨N, hN⟩ := h1.finite
      refine ⟨max N (-1 - (step1 n X j).start).toNat, fun i hi => ?_⟩
      have hw : ¬ (step1 n X j).wt i ≤ -1 := by simp only [wt]; omega
      simp only [addShift, hw, ite_false]
      exact hN i (by omega)
  · exact h1

/-! ## The chapter's example -/

/-- Start and first shift of a component; enough to tell the components below apart. -/
def label (X : HC) : ℤ × ℕ := (X.start, X.shift 0)

/-- `L(2) ⊙ HC_{0,0}`: starts `ρ`, `-ρ<2>`, `-3ρ<0>`, as in the chapter's picture. -/
theorem example_L2 : (odot 2 zero).map label = {(1, 0), (-1, 2), (-3, 0)} := by
  decide

/-! ## Comparison with the tensor product rule (Lemma `passend`) -/

/-- The tensor product rule for `f̃` on `L(n) ⊗ X` with the chapter's `ε = ∞` on `X`; a vertex of
`X` is its index `i`. -/
def ruleF (n : ℕ) (p : Fin (n + 1) × ℕ) : Option (Fin (n + 1) × ℕ) :=
  if ((L n).φ α p.1 : ℕ∞) > (⊤ : ℕ∞) then ((L n).f α p.1).map (·, p.2) else some (p.1, p.2 + 1)

/-- `f̃` always acts on the Harish-Chandra factor, so `L(n) ⊗ X` splits into the `n + 1` strings
`{e} × X`. -/
theorem ruleF_eq (n : ℕ) (p : Fin (n + 1) × ℕ) : ruleF n p = some (p.1, p.2 + 1) := by
  simp [ruleF]

/-- The string `{j} × X` has the weights of the component `j` of the algorithm. -/
theorem wt_component (n : ℕ) (X : HC) (j : Fin (n + 1)) (i : ℕ) :
    (component n X j).wt i = (L n).wt j 0 + X.wt i := by
  have : (component n X j).start = X.start + n - 2 * (j : ℕ) := by
    unfold component; split_ifs <;> rfl
  simp only [wt, this, L]; ring

/-! ## Monoidality (last theorem of the chapter) -/

/-- The chapter's claim for `E = L(n)`, `F = L(m)`: `(E ⊗ F) ⊙ X ≅ E ⊙ (F ⊙ X)`, shifts included. -/
def MonoidalAt (n m : ℕ) (X : HC) : Prop := odotSum (cg n m) X = odotUnion n (odot m X)

/-- **The claim fails** for `E = L(1)`, `F = L(2)`, `X = HC_{0,0}` in this reading. In the block of
weight `0` the left side has shifts `<0>, <0>`, the right side `<0>, <2>`. -/
theorem not_monoidalAt : ¬ MonoidalAt 1 2 zero := by
  intro h
  exact absurd (congrArg (Multiset.map label) h) (by decide)

end HC

/-! ## The corrected shift rule

The rule of the dissertation "Graduiertes Tensorieren für SL(2,ℝ)", Def. `allgemein-tensor`
(`rest2.tex`): for `M` in the block `mρ`, the `i`-th summand of `L(n) ⊗ M` that goes through the wall
is `T₋₁^{n-m-2i} T_m^{-1} M ⟨2i-2⟩`. A module translated out of the wall into the block `kρ` is *two*
strings, with starts `k` and `-2-k`, and both carry its shift. The literal algorithm `HC.odot` above
gives the shift to the lower one only.

Here a shift belongs to a whole component, as for modules, not to single vertices. -/

/-- A component: its start in units of `ρ`, and its shift. -/
abbrev Comp := ℤ × ℕ

namespace Comp

/-- The block of a start: reflection at the wall `-1` identifies `t` and `-2 - t`. -/
def block (t : ℤ) : ℤ := if -1 ≤ t then t else -2 - t

/-- The shift gained when `L(n)` moves a component from start `s` to start `t`. With `k`, `r` the
blocks of `s`, `t`, it is zero unless `r ≤ n - k - 2` (the summands through the wall), and there it is
`2i - 2` for `r = n - k - 2i`, plus `2` if the component is already a lower one (`s ≤ -2`); this is
`T₀^{-1} T₋₁^0 = Id ⊕ Id⟨2⟩`. -/
def gain (n : ℕ) (s t : ℤ) : ℕ :=
  if block t ≤ n - block s - 2 then
    (n - block s - 2 - block t).toNat + (if s ≤ -2 then 2 else 0)
  else 0

/-- `L(n) ⊙ X` with the corrected shifts. The starts are those of the literal algorithm. -/
def odot (n : ℕ) (X : Comp) : Multiset Comp :=
  (Multiset.range (n + 1)).map fun j : ℕ =>
    (X.1 + n - 2 * j, X.2 + gain n X.1 (X.1 + n - 2 * j))

def odotUnion (n : ℕ) (S : Multiset Comp) : Multiset Comp := S.bind (odot n)

def odotSum (E : Multiset ℕ) (X : Comp) : Multiset Comp := E.bind fun n => odot n X

/-- `2i - 2`, for the summand with block `n - k - 2i`, from a start `k ≥ -1`. -/
theorem gain_eq (n : ℕ) (k t : ℤ) (i : ℕ) (hk : -1 ≤ k) (hi : 1 ≤ i)
    (ht : block t = n - k - 2 * i) : gain n k t = 2 * i - 2 := by
  have hb : block k = k := by unfold block; split_ifs; rfl
  unfold gain; rw [hb, ht]; split_ifs <;> omega

/-- Below the wall the literal algorithm has the right shift `2(n - j)`, for a start `k ≥ -1`. -/
theorem gain_lower (n j : ℕ) (k : ℤ) (hk : -1 ≤ k) (hj : j ≤ n) (ht : k + n - 2 * j ≤ -1) :
    gain n k (k + n - 2 * j) = 2 * (n - j) := by
  unfold gain block; split_ifs <;> omega

/-- The two strings of a module coming out of the wall get the same shift. -/
theorem gain_symm (n : ℕ) (s t : ℤ) : gain n s (-2 - t) = gain n s t := by
  have : block (-2 - t) = block t := by unfold block; split_ifs <;> omega
  simp only [gain, this]

/-- The chapter's example is unchanged. -/
theorem example_L2 : odot 2 (-1, 0) = {(1, 0), (-1, 2), (-3, 0)} := by decide

/-- `L(3) ⊙ HC_{0,0}`: the component `0` now has the shift `⟨2⟩`; the literal algorithm has `⟨0⟩`. -/
theorem example_L3 : odot 3 (-1, 0) = {(2, 0), (0, 2), (-2, 2), (-4, 0)} := by decide

/-- `(L(n) ⊗ L(m)) ⊙ X ≅ L(n) ⊙ (L(m) ⊙ X)`, shifts included. -/
def MonoidalAt (n m : ℕ) (X : Comp) : Prop := odotSum (HC.cg n m) X = odotUnion n (odot m X)

instance (n m : ℕ) (X : Comp) : Decidable (MonoidalAt n m X) :=
  inferInstanceAs (Decidable (_ = _))

/-- The counterexample `HC.not_monoidalAt` disappears. -/
theorem monoidalAt_one_two : MonoidalAt 1 2 (-1, 0) := by unfold MonoidalAt; decide

/-! ### Proof of the theorem -/

open Finset

theorem gain_one_up (s : ℤ) : gain 1 s (s + 1) = if s = -2 then 2 else 0 := by
  unfold gain block; split_ifs <;> omega

theorem gain_one_down (s : ℤ) : gain 1 s (s - 1) = 0 := by
  unfold gain block; split_ifs <;> omega

theorem odot_zero (X : Comp) : odot 0 X = {X} := by
  obtain ⟨s, a⟩ := X
  have : gain 0 s s = 0 := by unfold gain block; split_ifs <;> omega
  simp [odot, this]

/-- `L(1) ⊙ –` on one component: one step up, one step down, and `⟨2⟩` exactly when a lower
component comes back to the wall. -/
theorem odot_one (s : ℤ) (a : ℕ) : odot 1 (s, a) =
    {(s + 1, a + if s = -2 then 2 else 0)} + {(s - 1, a)} := by
  have e : s + 1 - 2 = s - 1 := by ring
  simp only [odot, Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero]
  simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero, e, gain_one_up,
    gain_one_down, add_zero]
  exact Multiset.cons_swap _ _ _

theorem odot_eq_sum (n : ℕ) (s : ℤ) (a : ℕ) : odot n (s, a) =
    ∑ j ∈ range (n + 1), {(s + n - 2 * j, a + gain n s (s + n - 2 * j))} := by
  rw [← Multiset.sum_map_singleton (odot n (s, a)), odot, Multiset.map_map]; rfl

/-- The heart of the induction. At each start `u` between the two extreme ones, the two components
of `L(1) ⊙ (L(m+1) ⊙ X)` have the shifts of the two components of `L(m+2) ⊙ X` and `L(m) ⊙ X`,
possibly in the other order. -/
theorem gain_pair (m : ℕ) (s u : ℤ) (h1 : s - m ≤ u) (h2 : u ≤ s + m)
    (h3 : (u - s - m) % 2 = 0) :
    (gain (m + 1) s (u - 1) + (if u - 1 = -2 then 2 else 0) = gain (m + 2) s u ∧
      gain (m + 1) s (u + 1) = gain m s u) ∨
    (gain (m + 1) s (u - 1) + (if u - 1 = -2 then 2 else 0) = gain m s u ∧
      gain (m + 1) s (u + 1) = gain (m + 2) s u) := by
  have hs : block s = s ∧ -1 ≤ s ∨ block s = -2 - s ∧ s ≤ -2 := by
    unfold block; split_ifs <;> omega
  have hu : (block u = u ∧ block (u - 1) = u - 1 ∧ block (u + 1) = u + 1 ∧ 0 ≤ u) ∨
      (block u = -1 ∧ block (u - 1) = 0 ∧ block (u + 1) = 0 ∧ u = -1) ∨
      (block u = -2 - u ∧ block (u - 1) = -1 - u ∧ block (u + 1) = -3 - u ∧ u ≤ -2) := by
    unfold block; split_ifs <;> omega
  unfold gain
  generalize block s = k at *
  generalize block u = r at *
  generalize block (u - 1) = r₁ at *
  generalize block (u + 1) = r₂ at *
  push_cast
  rcases hs with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> rcases hu with ⟨rfl, rfl, rfl, hu⟩ | ⟨rfl, rfl, rfl, hu⟩ | ⟨rfl, rfl, rfl, hu⟩ <;>
    split_ifs <;> omega

theorem gain_top (m : ℕ) (s : ℤ) :
    gain (m + 1) s (s + m + 1) + (if s + m + 1 = -2 then 2 else 0) =
      gain (m + 2) s (s + m + 2) := by
  unfold gain block; push_cast; split_ifs <;> omega

theorem gain_bottom (m : ℕ) (s : ℤ) :
    gain (m + 1) s (s - m - 1) = gain (m + 2) s (s - m - 2) := by
  unfold gain block; push_cast; split_ifs <;> omega

/-- `L(1) ⊙ (L(m+1) ⊙ X) = L(m+2) ⊙ X ⊔ L(m) ⊙ X`. -/
theorem odotUnion_one_odot (m : ℕ) (X : Comp) :
    odotUnion 1 (odot (m + 1) X) = odot (m + 2) X + odot m X := by
  obtain ⟨s, a⟩ := X
  have hL : odotUnion 1 (odot (m + 1) (s, a)) =
      ∑ j ∈ range (m + 2),
        ({(s + m + 2 - 2 * j, a + gain (m + 1) s (s + m + 1 - 2 * j) +
            if s + m + 1 - 2 * (j : ℤ) = -2 then 2 else 0)} +
          {(s + m - 2 * j, a + gain (m + 1) s (s + m + 1 - 2 * j))} : Multiset Comp) := by
    rw [odotUnion, odot, Multiset.bind_map, Multiset.bind, Multiset.join]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => ?_)
    dsimp only
    rw [odot_one]
    push_cast
    have e1 : s + (m + 1) - 2 * (j : ℤ) = s + m + 1 - 2 * j := by ring
    have e2 : s + m + 1 - 2 * (j : ℤ) + 1 = s + m + 2 - 2 * j := by ring
    have e3 : s + m + 1 - 2 * (j : ℤ) - 1 = s + m - 2 * j := by ring
    rw [e1, e2, e3]
  rw [hL, sum_add_distrib, sum_range_succ' _ (m + 1), sum_range_succ _ (m + 1),
    odot_eq_sum, odot_eq_sum, sum_range_succ' _ (m + 2), sum_range_succ _ (m + 1)]
  have hmid : ∀ j ∈ range (m + 1),
      ({(s + m + 2 - 2 * ((j + 1 : ℕ) : ℤ), a + gain (m + 1) s (s + m + 1 - 2 * ((j + 1 : ℕ) : ℤ)) +
          if s + m + 1 - 2 * ((j + 1 : ℕ) : ℤ) = -2 then 2 else 0)} : Multiset Comp) +
        {(s + m - 2 * j, a + gain (m + 1) s (s + m + 1 - 2 * j))} =
      {(s + ((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ),
          a + gain (m + 2) s (s + ((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)))} +
        {(s + m - 2 * j, a + gain m s (s + m - 2 * j))} := by
    intro j hj
    have hj := mem_range.1 hj
    have e1 : s + m + 2 - 2 * ((j + 1 : ℕ) : ℤ) = s + m - 2 * j := by push_cast; ring
    have e2 : s + m + 1 - 2 * ((j + 1 : ℕ) : ℤ) = s + m - 2 * j - 1 := by push_cast; ring
    have e3 : s + m + 1 - 2 * (j : ℤ) = s + m - 2 * j + 1 := by ring
    have e4 : s + ((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) = s + m - 2 * j := by push_cast; ring
    rw [e1, e2, e3, e4, add_assoc a]
    rcases gain_pair m s (s + m - 2 * j) (by omega) (by omega) (by omega) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · rw [h, h', add_comm]
  have hmid' := sum_congr rfl hmid
  rw [sum_add_distrib, sum_add_distrib] at hmid'
  have e1 : s + m + 2 - 2 * ((0 : ℕ) : ℤ) = s + m + 2 := by simp
  have e2 : s + m + 1 - 2 * ((0 : ℕ) : ℤ) = s + m + 1 := by simp
  have e3 : s + ((m + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = s + m + 2 := by push_cast; ring
  have e4 : s + m - 2 * ((m + 1 : ℕ) : ℤ) = s - m - 2 := by push_cast; ring
  have e5 : s + m + 1 - 2 * ((m + 1 : ℕ) : ℤ) = s - m - 1 := by push_cast; ring
  have e6 : s + ((m + 2 : ℕ) : ℤ) - 2 * ((m + 1 + 1 : ℕ) : ℤ) = s - m - 2 := by push_cast; ring
  rw [e1, e2, e3, e4, e5, e6, add_assoc a, gain_top, gain_bottom]
  rw [add_add_add_comm, hmid']
  abel

theorem odotUnion_add (n : ℕ) (S T : Multiset Comp) :
    odotUnion n (S + T) = odotUnion n S + odotUnion n T := Multiset.add_bind _ _ _

theorem odotUnion_zero (S : Multiset Comp) : odotUnion 0 S = S := by
  rw [odotUnion, funext odot_zero, Multiset.bind_singleton, Multiset.map_id']

theorem odotUnion_one (m : ℕ) (S : Multiset Comp) :
    odotUnion 1 (odotUnion (m + 1) S) = odotUnion (m + 2) S + odotUnion m S := by
  simp only [odotUnion, Multiset.bind_assoc]
  rw [← Multiset.bind_add]
  exact Multiset.bind_congr fun X _ => odotUnion_one_odot m X

end Comp

namespace HC

/-- The neighbours of a highest weight: `L(1) ⊗ L(p) = L(p+1) ⊕ L(p-1)`. -/
def nbr : ℕ → Multiset ℕ
  | 0 => {1}
  | p + 1 => {p + 2} + {p}

theorem cg_zero (m : ℕ) : cg 0 m = {m} := by simp [cg]

/-- Clebsch–Gordan numbers: `L(1) ⊗ (L(n+1) ⊗ L(m)) = L(n+2) ⊗ L(m) ⊕ L(n) ⊗ L(m)`. -/
theorem cg_nbr (n m : ℕ) : (cg (n + 1) m).bind nbr = cg (n + 2) m + cg n m := by
  have key : ∀ (N k : ℕ), 2 * k ≤ N →
      (((Multiset.range (k + 1)).map fun a => N + 1 - 2 * a).bind nbr) =
        ((Multiset.range (k + 1)).map fun a => N + 2 - 2 * a) +
          (Multiset.range (k + 1)).map fun a => N - 2 * a := by
    intro N k hk
    rw [Multiset.bind_map, ← Multiset.bind_singleton, ← Multiset.bind_singleton,
      ← Multiset.bind_add]
    refine Multiset.bind_congr fun a ha => ?_
    have ha := Multiset.mem_range.1 ha
    obtain ⟨q, hq⟩ : ∃ q, N - 2 * a = q := ⟨_, rfl⟩
    rw [show N + 1 - 2 * a = q + 1 by omega, show N + 2 - 2 * a = q + 2 by omega, hq, nbr]
  unfold cg
  rcases Nat.lt_trichotomy m (n + 1) with h | h | h
  · rw [show min (n + 1) m = m by omega, show min (n + 2) m = m by omega,
      show min n m = m by omega]
    simpa only [Nat.add_right_comm n _ m] using key (n + m) m (by omega)
  · subst h
    rw [show min (n + 1) (n + 1) = n + 1 by omega, show min (n + 2) (n + 1) = n + 1 by omega,
      show min n (n + 1) = n by omega]
    have h0 := key (n + (n + 1)) n (by omega)
    have e : ∀ c, n + c + (n + 1) = n + (n + 1) + c := fun c => by omega
    simp only [e]
    rw [Multiset.range_succ (n + 1), Multiset.map_cons, Multiset.map_cons, Multiset.cons_bind, h0,
      show n + (n + 1) + 1 - 2 * (n + 1) = 0 by omega,
      show n + (n + 1) + 2 - 2 * (n + 1) = 1 by omega, nbr, Multiset.singleton_add,
      Multiset.cons_add]
  · rw [show min (n + 1) m = n + 1 by omega, show min (n + 2) m = n + 2 by omega,
      show min n m = n by omega]
    have h0 := key (n + m) (n + 1) (by omega)
    have e : ∀ c, n + c + m = n + m + c := fun c => by omega
    simp only [e]
    rw [h0, Multiset.range_succ (n + 2), Multiset.map_cons, Multiset.range_succ (n + 1),
      Multiset.map_cons (f := fun a => n + m - 2 * a), Multiset.add_cons, Multiset.cons_add,
      show n + m + 2 - 2 * (n + 2) = n + m - 2 * (n + 1) by omega]

theorem cg_one (m : ℕ) : cg 1 m = nbr m := by
  cases m with
  | zero => simp [cg, nbr]
  | succ p =>
    have h1 : 1 + (p + 1) - 2 = p := by omega
    have h2 : 1 + (p + 1) = p + 2 := by omega
    simp only [cg, nbr, show min 1 (p + 1) = 1 by omega, Multiset.range_succ, Multiset.range_zero,
      Multiset.map_cons, Multiset.map_zero, mul_one, mul_zero, h2]
    exact Multiset.cons_swap _ _ _

end HC

namespace Comp
theorem odotUnion_one' (p : ℕ) (X : Comp) :
    odotUnion 1 (odot p X) = odotSum (HC.nbr p) X := by
  cases p with
  | zero => simp [odot_zero, odotUnion, odotSum, HC.nbr]
  | succ p => rw [odotUnion_one_odot]; simp [odotSum, HC.nbr]

theorem odotUnion_one_odotSum (E : Multiset ℕ) (X : Comp) :
    odotUnion 1 (odotSum E X) = odotSum (E.bind HC.nbr) X := by
  simp only [odotSum, Multiset.bind_assoc]
  rw [odotUnion, Multiset.bind_assoc]
  exact Multiset.bind_congr fun p _ => odotUnion_one' p X

/-- **The chapter's last theorem, with the corrected shifts**: `(L(n) ⊗ L(m)) ⊙ X ≅ L(n) ⊙ (L(m) ⊙ X)`
for every component `X`. The proof follows the dissertation, Satz `hauptsatz`, 3): the case `L(1)`,
then induction on `n` with Clebsch–Gordan. -/
theorem monoidalAt (n m : ℕ) (X : Comp) : MonoidalAt n m X := by
  induction n using Nat.twoStepInduction with
  | zero => simp [MonoidalAt, HC.cg_zero, odotUnion_zero, odotSum]
  | one =>
    rw [MonoidalAt, HC.cg_one, odotUnion_one']
  | more n ih ih' =>
    unfold MonoidalAt at *
    have h := odotUnion_one n (odot m X)
    rw [← ih', odotUnion_one_odotSum, HC.cg_nbr, ← ih] at h
    have : odotSum (HC.cg (n + 2) m + HC.cg n m) X =
        odotSum (HC.cg (n + 2) m) X + odotSum (HC.cg n m) X := Multiset.add_bind _ _ _
    rw [this] at h
    exact add_right_cancel h
end Comp

theorem HC.start_odot (n : ℕ) (X : HC) (a : ℕ) :
    (HC.odot n X).map HC.start = (Comp.odot n (X.start, a)).map Prod.fst := by
  rw [HC.odot_eq, Comp.odot, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp, HC.component]; split_ifs <;> rfl

theorem HC.start_odotUnion (n : ℕ) (S : Multiset HC) (T : Multiset Comp)
    (h : S.map HC.start = T.map Prod.fst) :
    (HC.odotUnion n S).map HC.start = (Comp.odotUnion n T).map Prod.fst := by
  have e1 : (HC.odotUnion n S).map HC.start =
      (S.map HC.start).bind fun s => (Comp.odot n (s, 0)).map Prod.fst := by
    rw [HC.odotUnion, Multiset.map_bind, Multiset.bind_map]
    exact Multiset.bind_congr fun X _ => HC.start_odot n X 0
  have e2 : (Comp.odotUnion n T).map Prod.fst =
      (T.map Prod.fst).bind fun s => (Comp.odot n (s, 0)).map Prod.fst := by
    rw [Comp.odotUnion, Multiset.map_bind, Multiset.bind_map]
    refine Multiset.bind_congr fun X _ => ?_
    simp only [Comp.odot, Multiset.map_map, Function.comp_def]
  rw [e1, e2, h]

/-- Without the shifts the claim also holds for the literal algorithm: it has the same starts. -/
theorem HC.monoidal_starts (n m : ℕ) (X : HC) :
    (HC.odotSum (HC.cg n m) X).map HC.start = (HC.odotUnion n (HC.odot m X)).map HC.start := by
  rw [HC.start_odotUnion n _ _ (HC.start_odot m X 0), ← Comp.monoidalAt n m (X.start, 0)]
  rw [HC.odotSum, Comp.odotSum, Multiset.map_bind, Multiset.map_bind]
  exact Multiset.bind_congr fun p _ => HC.start_odot p X 0

/-! ## The literal algorithm for `F = L(1)` -/

section
open Finset

/-- The copy of `X` that starts at `u`, with `⟨c⟩` added at and below the wall if `u ≤ -1`. -/
def HC.moved (X : HC) (u : ℤ) (c : ℕ) : HC :=
  if u ≤ -1 then HC.addShift c ⟨u, X.shift⟩ else ⟨u, X.shift⟩

theorem HC.moved_zero (X : HC) (u : ℤ) : X.moved u 0 = ⟨u, X.shift⟩ := by
  simp [HC.moved, HC.addShift]

theorem HC.moved_of_lt (X : HC) (u : ℤ) (c : ℕ) (h : -1 < u) : X.moved u c = ⟨u, X.shift⟩ := by
  simp [HC.moved, h]

theorem HC.odot_eq_sum (n : ℕ) (X : HC) :
    HC.odot n X = ∑ j ∈ range (n + 1), {X.moved (X.start + n - 2 * j) (2 * (n - j))} := by
  rw [← Multiset.sum_map_singleton (HC.odot n X), HC.odot_eq, Multiset.map_map]; rfl

/-- For `F = L(1)` and any `X` starting at or above the wall the literal algorithm is right, whatever
shifts `X` carries: the first step creates no shift. -/
theorem HC.monoidalAt_one (n : ℕ) (X : HC) (hs : -1 ≤ X.start) : HC.MonoidalAt n 1 X := by
  have hF : HC.odot 1 X = {(⟨X.start + 1, X.shift⟩ : HC)} + {(⟨X.start - 1, X.shift⟩ : HC)} := by
    rw [HC.odot_eq_sum, sum_range_succ, sum_range_one]
    rw [HC.moved_of_lt _ _ _ (by push_cast; omega)]
    simp only [Nat.sub_self, mul_zero, HC.moved_zero]
    congr 3 <;> (push_cast; ring)
  have hR : HC.odotUnion n (HC.odot 1 X) =
      HC.odot n ⟨X.start + 1, X.shift⟩ + HC.odot n ⟨X.start - 1, X.shift⟩ := by
    rw [hF, HC.odotUnion, Multiset.add_bind, Multiset.singleton_bind, Multiset.singleton_bind]
  rw [HC.MonoidalAt, hR]
  cases n with
  | zero =>
    have h0 : ∀ Y : HC, HC.odot 0 Y = {Y} := fun Y => by
      rw [HC.odot_eq_sum, sum_range_one]; simp [HC.moved_zero]
    rw [HC.cg_zero, HC.odotSum, Multiset.singleton_bind, h0, h0, hF]
  | succ n =>
    have hcg : HC.cg (n + 1) 1 = {n + 2} + {n} := by
      simp only [HC.cg, show min (n + 1) 1 = 1 by omega, Multiset.range_succ, Multiset.range_zero,
        Multiset.map_cons, Multiset.map_zero, show n + 1 + 1 - 2 * 1 = n by omega,
        show n + 1 + 1 - 2 * 0 = n + 2 by omega]
      exact Multiset.cons_swap _ _ _
    rw [hcg, HC.odotSum, Multiset.add_bind, Multiset.singleton_bind, Multiset.singleton_bind,
      HC.odot_eq_sum, HC.odot_eq_sum, HC.odot_eq_sum, HC.odot_eq_sum,
      sum_range_succ' _ (n + 2), sum_range_succ _ (n + 1),
      sum_range_succ' _ (n + 1), sum_range_succ _ (n + 1)]
    obtain ⟨P, hP⟩ : ∃ P : ℤ → ℕ → Multiset HC, ∀ u c, P u c = {X.moved u c} :=
      ⟨_, fun _ _ => rfl⟩
    have hX : ∀ (Y : HC) (u : ℤ) (c : ℕ), Y.shift = X.shift →
        ({Y.moved u c} : Multiset HC) = P u c := by
      intro Y u c h; rw [hP, HC.moved, HC.moved, h]
    have hX1 := fun u c => hX ⟨X.start + 1, X.shift⟩ u c rfl
    have hX2 := fun u c => hX ⟨X.start - 1, X.shift⟩ u c rfl
    simp only [← hP, hX1, hX2]
    have key : ∀ (u v : ℤ) (c d : ℕ), u = v → c = d → P u c = P v d := by
      rintro _ _ _ _ rfl rfl; rfl
    have hA : ∑ j ∈ range (n + 1), P (X.start + ((n + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))
          (2 * (n + 2 - (j + 1))) =
        ∑ j ∈ range (n + 1), P (X.start - 1 + ((n + 1 : ℕ) : ℤ) - 2 * (j : ℤ))
          (2 * (n + 1 - j)) :=
      sum_congr rfl fun j _ => key _ _ _ _ (by push_cast; ring) (by omega)
    have hB : ∑ j ∈ range (n + 1), P (X.start + (n : ℤ) - 2 * (j : ℤ)) (2 * (n - j)) =
        ∑ j ∈ range (n + 1), P (X.start + 1 + ((n + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))
          (2 * (n + 1 - (j + 1))) :=
      sum_congr rfl fun j _ => key _ _ _ _ (by push_cast; ring) (by omega)
    have hC : P (X.start + ((n + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) (2 * (n + 2 - 0)) =
        P (X.start + 1 + ((n + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) (2 * (n + 1 - 0)) := by
      rw [hP, hP, HC.moved_of_lt _ _ _ (by push_cast; omega),
        HC.moved_of_lt _ _ _ (by push_cast; omega)]
      congr 2; push_cast; ring
    have hD : P (X.start + ((n + 2 : ℕ) : ℤ) - 2 * ((n + 1 + 1 : ℕ) : ℤ))
          (2 * (n + 2 - (n + 1 + 1))) =
        P (X.start - 1 + ((n + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) (2 * (n + 1 - (n + 1))) :=
      key _ _ _ _ (by push_cast; ring) (by omega)
    rw [hA, hB, hC, hD]
    abel

end

/-! ## Sign convention

`⟨k⟩` above means `M⟨k⟩_n = M_{n+k}` (dissertation, §`gradKat`). With `M⟨k⟩_n = M_{n-k}`
(Straser's thesis, appendix 5.4, and the 2012-01 draft of the dissertation) the same modules carry
the negated shifts, so the rule reads `⟨-(2i-2)⟩`. `SignedComp.odot c` is the rule with the shifts
multiplied by `c`: take `c = 1` for the first convention and `c = -1` for the second. The theorem
holds for every `c`, so associativity cannot decide the sign; the degrees of the quiver arrows do
(see `notes/chapter_outline.md`, 3.2). -/

namespace SignedComp

/-- The rule with the shift `c * gain`, and shifts in `ℤ`. -/
def odot (c : ℤ) (n : ℕ) (X : ℤ × ℤ) : Multiset (ℤ × ℤ) :=
  (Multiset.range (n + 1)).map fun j : ℕ =>
    (X.1 + n - 2 * j, X.2 + c * Comp.gain n X.1 (X.1 + n - 2 * j))

theorem odot_map (c b : ℤ) (n : ℕ) (X : Comp) :
    odot c n (X.1, b + c * X.2) = (Comp.odot n X).map fun Y => (Y.1, b + c * Y.2) := by
  simp only [odot, Comp.odot, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  push_cast; ring_nf

/-- `(L(n) ⊗ L(m)) ⊙ X ≅ L(n) ⊙ (L(m) ⊙ X)` in every sign convention. -/
theorem monoidal (c : ℤ) (n m : ℕ) (X : ℤ × ℤ) :
    ((HC.cg n m).bind fun p => odot c p X) = (odot c m X).bind (odot c n) := by
  obtain ⟨s, b⟩ := X
  have h0 : ∀ p, odot c p (s, b) = (Comp.odot p (s, 0)).map fun Y => (Y.1, b + c * Y.2) := by
    intro p; simpa using odot_map c b p (s, 0)
  have h := congrArg (Multiset.map fun Y : Comp => (Y.1, b + c * (Y.2 : ℤ)))
    (Comp.monoidalAt n m (s, 0))
  rw [Comp.odotSum, Comp.odotUnion, Multiset.map_bind, Multiset.map_bind] at h
  simp only [h0]
  rw [h, Multiset.bind_map]
  exact Multiset.bind_congr fun Y _ => (odot_map c b n Y).symm
end SignedComp
end CrystalSL2
