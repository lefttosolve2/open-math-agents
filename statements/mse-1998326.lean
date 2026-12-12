import Mathlib

/-!
# No natural number is at least every natural number

The question asks which elements are in `M = {n ∈ ℕ | ∀ z ∈ ℕ, z ≤ n}`; the expected answer is that `M` is empty.
Formalized here: no natural number `n` satisfies `∀ z, z ≤ n`.

Source: https://math.stackexchange.com/questions/1998326
-/

namespace OMA.S_mse_1998326

theorem main : ∀ n : ℕ, ¬ ∀ z : ℕ, z ≤ n := by
  sorry

end OMA.S_mse_1998326
