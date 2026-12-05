import Mathlib

/-!
# Only the whole integers contain both 5Z and 7Z

The question asks for a proof that no proper subgroup of `(ℤ, +)` contains both `5ℤ` and `7ℤ`.
Formalized here: an additive subgroup of `ℤ` containing all multiples of `5` and of `7` is `ℤ`.

Source: https://math.stackexchange.com/questions/2852482
-/

namespace OMA.S_mse_2852482

theorem main : ∀ H : AddSubgroup ℤ, (∀ x : ℤ, 5 * x ∈ H) → (∀ x : ℤ, 7 * x ∈ H) → H = ⊤ := by
  sorry

end OMA.S_mse_2852482
