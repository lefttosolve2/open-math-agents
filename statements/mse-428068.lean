import Mathlib

/-!
# Left and right inverses of a matrix agree

The question asks: if `AR = I` and `LA = I`, how does one show `L = R`?
Formalized here: for real `n × n` matrices `A R L` with `A * R = 1` and `L * A = 1`, `L = R`.

Source: https://math.stackexchange.com/questions/428068
-/

namespace OMA.S_mse_428068

theorem main : ∀ (n : ℕ) (A R L : Matrix (Fin n) (Fin n) ℝ), A * R = 1 → L * A = 1 → L = R := by
  sorry

end OMA.S_mse_428068
