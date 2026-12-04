import OMAStatements.S_mo_204369
open MeasureTheory OMA.S_mo_204369

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by
  have hg (s : ℝ) : gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s^2 / 4) := by
    unfold gaussianLaplace
    have hexp (t : ℝ) : Real.exp (-t^2 - s*t) = Real.exp (s^2 / 4) * Real.exp (-(t+s/2)^2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hexp, integral_const_mul]
    have htrans : (∫ t : ℝ, Real.exp (-(t + s / 2)^2)) = ∫ t : ℝ, Real.exp (-t^2) := by
      simpa using (integral_add_right_eq_self (fun t : ℝ => Real.exp (-t^2)) (s / 2))
    rw [htrans]
    have hgauss := integral_gaussian (1 : ℝ)
    simp only [neg_one_mul, div_one] at hgauss
    rw [hgauss]
    ring
  constructor
  · exact hg
  · have hl : (fun x => Real.log (gaussianLaplace x)) = fun x : ℝ => x^2 / 4 + Real.log (Real.sqrt Real.pi) := by
      funext x
      rw [hg, Real.log_mul (by positivity : Real.sqrt Real.pi ≠ 0) (by positivity : Real.exp (x^2 / 4) ≠ 0), Real.log_exp]
      ring
    rw [hl]
    have hder1 : deriv (fun y : ℝ => y^2 / 4) = fun y : ℝ => y / 2 := by
      funext y
      rw [deriv_div_const, deriv_pow_field]
      ring
    have hder2 : deriv (fun y : ℝ => y / 2) = fun _ : ℝ => (1 / 2 : ℝ) := by
      funext y
      simp [deriv_div_const]
    have hthird : deriv (deriv (deriv (fun x : ℝ => x^2 / 4 + Real.log (Real.sqrt Real.pi)))) = fun _ : ℝ => 0 := by
      funext s
      simp
      rw [hder1, hder2]
      simp
    constructor
    · intro s
      exact congrFun hthird s
    · intro n
      induction n with
      | zero => exact hthird
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        simp