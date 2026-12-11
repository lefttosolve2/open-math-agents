import Mathlib

/-!
# Every homomorphism ℚ → ℤ/mℤ is trivial

The question: prove that every group homomorphism `f : ℚ → ℤ/mℤ` is trivial. Here `m ≥ 1` (the hypothesis `m ≠ 0`), as `ℤ/mℤ` is meant as a finite cyclic group. For any `q`, `f(q) = f(m · (q/m)) = m · f(q/m) = 0`.

Source: https://math.stackexchange.com/questions/1987010
-/

namespace OMA.S_mse_1987010

theorem main : ∀ m : ℕ, m ≠ 0 → ∀ f : ℚ →+ ZMod m, ∀ q : ℚ, f q = 0 := by
  sorry

end OMA.S_mse_1987010
