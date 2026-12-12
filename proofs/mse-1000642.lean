import OMAStatements.S_mse_1000642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1000642.main := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have e : ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 := by simp
  rw [e, sub_zero] at h
  have hf : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) = (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    funext n
    simp
  rw [hf, h.tsum_eq]
  have hp2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  linarith
