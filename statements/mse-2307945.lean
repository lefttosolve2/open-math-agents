import Mathlib

/-!
# There are no matrices with AB - BA = kI

The question asks to prove there are no matrices `A, B` with `AB − BA = kI` and `k ≠ 0`.
Formalized here: for `n > 0`, complex `n × n` matrices `A B` and `k ≠ 0`, `A * B - B * A ≠ k • 1`.

Source: https://math.stackexchange.com/questions/2307945
-/

namespace OMA.S_mse_2307945

theorem main : ∀ (n : ℕ), 0 < n → ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℂ), k ≠ 0 → A * B - B * A ≠ k • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  sorry

end OMA.S_mse_2307945
