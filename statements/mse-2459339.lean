import Mathlib

/-!
# If aⁿ = a for all a in a ring R, with n a positive even integer, then −a = a

The question: let `R` be a ring with a positive even integer `n` such that `aⁿ = a` for every `a ∈ R`; show `−a = a` for every `a`. Since `n` is even, `−a = (−a)ⁿ = aⁿ = a`. The ring need not be commutative.

Source: https://math.stackexchange.com/questions/2459339
-/

namespace OMA.S_mse_2459339

theorem main : ∀ (R : Type) [Ring R], (∃ n : ℕ, 0 < n ∧ Even n ∧ ∀ a : R, a ^ n = a) → ∀ a : R, -a = a := by
  sorry

end OMA.S_mse_2459339
