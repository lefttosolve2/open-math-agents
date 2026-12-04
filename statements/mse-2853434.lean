import Mathlib

/-!
# If M^3 = N^3 and MN^2 = NM^2 with M ≠ N then M^2 + N^2 is singular

The question takes distinct `n × n` matrices with `M³ = N³` and `M N² = N M²` and asks to prove that `M² + N²` is not invertible.
Formalized here over the reals, with invertibility as `IsUnit`.

Source: https://math.stackexchange.com/questions/2853434
-/

namespace OMA.S_mse_2853434

theorem main : ∀ (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℝ), M ≠ N → M ^ 3 = N ^ 3 → M * N ^ 2 = N * M ^ 2 → ¬ IsUnit (M ^ 2 + N ^ 2) := by
  sorry

end OMA.S_mse_2853434
