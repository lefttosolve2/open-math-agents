import OMAStatements.S_mse_1056466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1056466.main := by
  intro f h
  have h0 : f 0 = 0 := abs_nonpos_iff.mp (by simpa using h 0)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  rw [h0]
  simp only [sub_zero] at hx ⊢
  exact lt_of_le_of_lt (h x) hx
