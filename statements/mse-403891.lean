import Mathlib

/-!
# x_1/x_n + x_2/x_(n-1) + ... + x_n/x_1 >= n

The question asks to show `x_1/x_n + x_2/x_{n-1} + ... + x_n/x_1 ≥ n` for any positive reals `x_1, ..., x_n`.
Formalized here with `x : Fin n → ℝ`, pairing index `i` with `Fin.rev i`.

Source: https://math.stackexchange.com/questions/403891
-/

namespace OMA.S_mse_403891

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, 0 < x i) → (n : ℝ) ≤ ∑ i, x i / x (Fin.rev i) := by
  sorry

end OMA.S_mse_403891
