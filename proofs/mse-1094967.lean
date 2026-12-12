import OMAStatements.S_mse_1094967
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1094967.main := by
  intro n A h
  have hji : ∀ i j, A j i = -A i j := by
    intro i j
    have h1 := congrFun (congrFun h i) j
    simpa using h1
  have e : (A * A).trace = -∑ i, ∑ j, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hji i j]
    ring
  rw [e, neg_nonpos]
  positivity
