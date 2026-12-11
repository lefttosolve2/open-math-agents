import Mathlib

/-!
# Σ_{i=1}^n i · i! = (n + 1)! - 1

The question asks to prove by induction that `Σ_{i=1}^n i · i! = (n + 1)! - 1` for all integers `n ≥ 1`.

Source: https://math.stackexchange.com/questions/326105
-/

namespace OMA.S_mse_326105

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, i * Nat.factorial i = Nat.factorial (n + 1) - 1 := by
  sorry

end OMA.S_mse_326105
