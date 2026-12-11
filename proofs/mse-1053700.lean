import OMAStatements.S_mse_1053700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1053700.main := by
  intro x hx
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hx (1 / 2) (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq] at h
  have h2 : ((|x n - x N| : ℤ) : ℝ) < 1 := by
    push_cast
    linarith
  have h3 : |x n - x N| < 1 := by exact_mod_cast h2
  rw [abs_lt] at h3
  omega
