import Mathlib

/-!
# A nonempty open subset of ℝ has no minimum

The question: show that an open set of real numbers has no smallest element. Stated as: no element `m` of an open `U ⊆ ℝ` is below every element of `U`. If `m ∈ U`, some interval `(m − ε, m + ε)` lies in `U`, and `m − ε/2 < m` is in it.

Source: https://math.stackexchange.com/questions/901869
-/

namespace OMA.S_mse_901869

theorem main : ∀ U : Set ℝ, IsOpen U → ¬ ∃ m ∈ U, ∀ x ∈ U, m ≤ x := by
  sorry

end OMA.S_mse_901869
