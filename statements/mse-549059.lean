import Mathlib

/-!
# m^2 + mn + n^2 is even iff m and n are both even

The question asks how to prove that `m² + mn + n²` is even if and only if `m` and `n` are both even.
Formalized here: for integers `m n`, `Even (m ^ 2 + m * n + n ^ 2) ↔ Even m ∧ Even n`.

Source: https://math.stackexchange.com/questions/549059
-/

namespace OMA.S_mse_549059

theorem main : ∀ m n : ℤ, Even (m ^ 2 + m * n + n ^ 2) ↔ (Even m ∧ Even n) := by
  sorry

end OMA.S_mse_549059
