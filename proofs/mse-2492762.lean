import OMAStatements.S_mse_2492762
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2492762.main := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε ^ 2, by positivity, ?_⟩
  intro x hx y hy hxy
  rw [Real.dist_eq] at hxy ⊢
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have sx := Real.sq_sqrt hx0
  have sy := Real.sq_sqrt hy0
  have a0 := Real.sqrt_nonneg x
  have b0 := Real.sqrt_nonneg y
  have key : |Real.sqrt x - Real.sqrt y| ^ 2 ≤ |x - y| := by
    rw [sq_abs]
    rcases le_total (Real.sqrt y) (Real.sqrt x) with h | h
    · exact le_abs.mpr (Or.inl (by nlinarith))
    · exact le_abs.mpr (Or.inr (by nlinarith))
  by_contra hc
  push_neg at hc
  nlinarith [abs_nonneg (Real.sqrt x - Real.sqrt y)]
