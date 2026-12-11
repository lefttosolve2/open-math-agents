import Mathlib

/-!
# Two nontrivial subgroups of ℚ have nontrivial intersection

The question: prove that any two nontrivial subgroups of `(ℚ, +)` have nontrivial intersection. If `a ≠ 0` lies in `H` and `b ≠ 0` in `K`, then `den(a)·a = num(a) ∈ H` and `num(b) ∈ K`, so the nonzero integer `num(a)·num(b)` lies in both.

Source: https://math.stackexchange.com/questions/2013483
-/

namespace OMA.S_mse_2013483

theorem main : ∀ H K : AddSubgroup ℚ, H ≠ ⊥ → K ≠ ⊥ → ∃ x : ℚ, x ≠ 0 ∧ x ∈ H ∧ x ∈ K := by
  sorry

end OMA.S_mse_2013483
