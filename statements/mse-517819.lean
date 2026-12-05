import Mathlib

/-!
# Infinitely many natural numbers have a rational square root

The question asks whether there are infinitely many natural numbers whose square root is rational.
Formalized here: the set of naturals `n` such that `√n` equals the cast of some rational is infinite.

Source: https://math.stackexchange.com/questions/517819
-/

namespace OMA.S_mse_517819

theorem main : Set.Infinite {n : ℕ | ∃ q : ℚ, (q : ℝ) = Real.sqrt n} := by
  sorry

end OMA.S_mse_517819
