import Mathlib

/-!
# f(m, n) = 3n - 4m on Z x Z is surjective but not injective

The question asks whether `f : ℤ × ℤ → ℤ`, `f(m, n) = 3n - 4m`, is injective and whether it is surjective.
It is surjective and not injective. Formalized here as both facts together.

Source: https://math.stackexchange.com/questions/3684722
-/

namespace OMA.S_mse_3684722

theorem main : ¬ Function.Injective (fun p : ℤ × ℤ => 3 * p.2 - 4 * p.1) ∧ Function.Surjective (fun p : ℤ × ℤ => 3 * p.2 - 4 * p.1) := by
  sorry

end OMA.S_mse_3684722
