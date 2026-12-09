import Mathlib

/-!
# If AB is one-to-one, then B is one-to-one

The question: `A` is `n × k`, `B` is `k × n`; if `AB` is one-to-one as a linear transformation, then so is `B`. Stated over `ℝ` for `x ↦ ABx` and `x ↦ Bx`. If `Bx = By` then `ABx = ABy`, so `x = y`.

Source: https://math.stackexchange.com/questions/1823943
-/

namespace OMA.S_mse_1823943

theorem main : ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ), Function.Injective (A * B).mulVec → Function.Injective B.mulVec := by
  sorry

end OMA.S_mse_1823943
