import OMAStatements.S_mo_481875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  let a := (5+Real.sqrt 29)/2
  let b := a⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hsq : a^2 - 5*a = 1 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)
    dsimp [a]
    nlinarith
  have hab : a*b = 1 := mul_inv_cancel₀ ha.ne'
  have hdiff : a-b = 5 := by
    have h : a*(a-b-5)=0 := by linear_combination hsq-hab
    linarith [(mul_eq_zero.mp h).resolve_left ha.ne']
  have h2 : a^2+b^2=27 := by nlinarith [congrArg (fun t : ℝ => t^2) hdiff]
  have h6 : a^6+b^6=19602 := by
    have h := congrArg (fun t : ℝ => t^3) h2
    have hprod : a^2*b^2=1 := by rw [←mul_pow,hab,one_pow]
    linear_combination h - 3*(a^2+b^2)*hprod - 3*h2
  change (2:ℝ)^6 * ((Real.sqrt a)^(12:ℤ) + (Real.sqrt a)^(-12:ℤ))^2 = _
  rw [show (-12:ℤ) = -(12:ℤ) from rfl, zpow_neg,
    show (12:ℤ) = ((12:ℕ):ℤ) from rfl, zpow_natCast]
  rw [show (Real.sqrt a)^12 = a^6 by
    rw [show (12:ℕ)=2*6 by decide, pow_mul, Real.sq_sqrt ha.le]]
  rw [← inv_pow]
  change (2:ℝ)^6 * (a^6+b^6)^2 = _
  rw [h6]
  norm_num
