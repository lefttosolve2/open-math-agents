import OMAStatements.S_mo_214942

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have h : 0 < (4 * t)⁻¹ := by positivity
  convert (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact h (m : ℝ)).div_const
    (Real.sqrt (4 * Real.pi * t)) using 1
  · funext x
    have hexp : -x ^ 2 / (4 * t) = -((4 * t)⁻¹) * x ^ 2 := by
      rw [div_eq_mul_inv]
      ring
    simp only [Real.rpow_natCast, hexp, mul_div_assoc]
  · simp
