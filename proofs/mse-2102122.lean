import OMAStatements.S_mse_2102122
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2102122.main := by
  intro a b h
  have h0 := h 0
  have h1 := h 1
  simp only [neg_zero, Real.exp_zero, mul_one] at h0
  have hb : b = -a := by linarith
  rw [hb] at h1
  have hE : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have hF : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hfac : a * (Real.exp 1 - Real.exp (-1)) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hfac with ha | ha
  · exact ⟨ha, by simp [hb, ha]⟩
  · exfalso
    linarith
