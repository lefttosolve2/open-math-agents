import OMAStatements.S_mo_506109

namespace OMA.S_mo_506109

/-- The derivative of the prime density `P x = 1 / log x` at a point where the logarithm is
nonzero: `P'(x) = -(x * (log x)^2)⁻¹`. -/
lemma hasDerivAt_P {x : ℝ} (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    HasDerivAt P (-(x⁻¹) / (Real.log x) ^ 2) x := by
  have h : HasDerivAt (fun y : ℝ => (Real.log y)⁻¹) (-(x⁻¹) / (Real.log x) ^ 2) x :=
    (Real.hasDerivAt_log hx).inv hlog
  have hP : P = fun y : ℝ => (Real.log y)⁻¹ := by
    funext y
    simp [P, one_div]
  rw [hP]
  exact h

end OMA.S_mo_506109

theorem OMA.solution : type_of% @OMA.S_mo_506109.main := by
  intro u hu hu1
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hlogu : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu hu1
  have hlogu2 : Real.log (u ^ 2) = 2 * Real.log u := by
    rw [Real.log_pow]
    norm_num
  have hlogu2ne : Real.log (u ^ 2) ≠ 0 := by
    rw [hlogu2]
    exact mul_ne_zero (by norm_num) hlogu
  have hu2n : u ^ 2 ≠ 0 := by positivity
  have h2log : 2 * Real.log u ≠ 0 := mul_ne_zero (by norm_num) hlogu
  have hderiv : deriv OMA.S_mo_506109.P (u ^ 2) =
      -((u ^ 2)⁻¹) / (Real.log (u ^ 2)) ^ 2 := by
    have hP : OMA.S_mo_506109.P = fun y : ℝ => (Real.log y)⁻¹ := by
      funext y
      simp [OMA.S_mo_506109.P, one_div]
    rw [hP, deriv_fun_inv'' (Real.differentiableAt_log (by positivity)) hlogu2ne, Real.deriv_log]
  rw [hderiv]
  simp only [OMA.S_mo_506109.P]
  rw [hlogu2]
  field_simp
  ring
