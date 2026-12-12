import OMAStatements.S_mse_901869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_901869.main := by
  rintro U hU ⟨m, hm, hmin⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU m hm
  have hd : dist (m - ε / 2) m < ε := by
    rw [Real.dist_eq]
    have e : m - ε / 2 - m = -(ε / 2) := by ring
    rw [e, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < ε / 2)]
    linarith
  have hmem : m - ε / 2 ∈ U := hball (Metric.mem_ball.mpr hd)
  linarith [hmin _ hmem]
