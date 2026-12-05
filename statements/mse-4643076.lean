import Mathlib

/-!
# Maximum of ab + ac + bc for natural a + b + c = 20

The question asks for the maximum of `ab + ac + bc` when `a + b + c = 20` with `a, b, c ∈ ℕ`.
Formalized here: the greatest value is `133` (attained at `7, 7, 6`).

Source: https://math.stackexchange.com/questions/4643076
-/

namespace OMA.S_mse_4643076

theorem main : IsGreatest {s : ℕ | ∃ a b c : ℕ, a + b + c = 20 ∧ s = a * b + a * c + b * c} 133 := by
  sorry

end OMA.S_mse_4643076
