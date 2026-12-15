import CrystalSL2.HarishChandra

/-!
# Kernel check of small cases

Superseded by the general proof `Comp.monoidalAt`; kept as an independent check by computation.

Takes about 7 minutes, so it is not part of the default build. Run it with
`lake build CrystalSL2.Checks`.
-/

namespace CrystalSL2.Comp

/-- Checked by the kernel for `n, m ≤ 6`, starts `-5 ≤ s ≤ 5` and shifts `0, 2, 4`. -/
theorem monoidalAt_small : ∀ n < 7, ∀ m < 7, ∀ s < 11, ∀ a < 3,
    MonoidalAt n m ((s : ℕ) - 5, 2 * a) := by
  decide +kernel

end CrystalSL2.Comp
