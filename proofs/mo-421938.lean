import OMAStatements.S_mo_421938
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  dsimp
  constructor
  · simp
  · have hden : 0 < Real.sqrt (4 * Real.pi * t) := by
      apply Real.sqrt_pos.2
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have h4t : 0 < (4 * t : ℝ) := by positivity
    have hs : (x - y)^2 < (x + y)^2 := by
      nlinarith
    have he : Real.exp (-(x + y)^2 / (4 * t)) < Real.exp (-(x - y)^2 / (4 * t)) := by
      apply Real.exp_lt_exp.mpr
      have hneg : -(x + y)^2 < -(x - y)^2 := neg_lt_neg hs
      exact (div_lt_div_iff_of_pos_right h4t).2 hneg
    have hd : 0 < Real.exp (-(x - y)^2 / (4 * t)) - Real.exp (-(x + y)^2 / (4 * t)) := by
      linarith
    exact div_pos hd hden
