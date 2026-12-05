import OMAStatements.S_mo_285531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  have hd (s : ℝ) : deriv (fun x : ℝ => s * x ^ 2) = fun x => 2 * s * x := by
    funext x
    have h := (((hasDerivAt_id x).pow 2).const_mul s).deriv
    convert h using 1 <;> norm_num <;> ring
  have he (s : ℝ) : deriv (deriv (fun x : ℝ => s * x ^ 2)) 0 = 2*s := by
    rw [hd]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2*s)).deriv
  dsimp only
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num
