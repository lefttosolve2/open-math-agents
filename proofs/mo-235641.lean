import OMAStatements.S_mo_235641
import Mathlib

/-!
# Marginal Invariance in Finite Markov Chains Under Upstream Changes

If two upstream-transition pairs `(p, A)` and `(q, C)` induce the same marginal on the
separator `J` (`∀ j, ∑ i, p i * A i j = ∑ i, q i * C i j`), then fixing the downstream
transition matrix `B : J → K → ℝ` gives the same marginal on `K`.
-/

/-- Swapping summation order factors out `B j k` and reduces downstream marginal equality to
equality of separator marginals on `J`. -/
theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, h j]
