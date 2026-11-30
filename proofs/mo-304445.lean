import OMAStatements.S_mo_304445
import Mathlib

-- Problem: zeta-regularized determinant of the circle (MathOverflow 304445)
-- Credit: @yhay81
-- Disproof: by the chain rule and zeta'(0) = -log(2 pi)/2 (deriv_riemannZeta_zero), the derivative
-- of 2 zeta(2s) at 0 is 4 zeta'(0) = -2 log(2 pi), so exp(-zeta_{S1}'(0)) = (2 pi)^2 = 4 pi^2,
-- which is not 2 pi.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  show ¬ (Complex.exp (-(deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0)) = 2 * Real.pi)
  have hd : HasDerivAt (fun s : ℂ => 2 * riemannZeta (2 * s)) (2 * (deriv riemannZeta 0 * 2)) 0 := by
    have h1 : HasDerivAt riemannZeta (deriv riemannZeta 0) (2 * (0 : ℂ)) := by
      rw [mul_zero]
      exact (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
    exact (h1.comp 0 h2).const_mul 2
  rw [hd.deriv, deriv_riemannZeta_zero]
  have e : -(2 * (-Complex.log (2 * Real.pi) / 2 * 2)) = 2 * Complex.log (2 * Real.pi) := by ring
  have w0 : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  have e2 : Complex.exp (2 * Complex.log (2 * Real.pi)) = (2 * Real.pi) ^ 2 := by
    rw [show (2 : ℂ) * Complex.log (2 * Real.pi) = ((2 : ℕ) : ℂ) * Complex.log (2 * Real.pi) by
      norm_num, Complex.exp_nat_mul, Complex.exp_log w0]
  rw [e, e2]
  intro h
  have h' : ((2 * Real.pi) ^ 2 : ℝ) = 2 * Real.pi := by exact_mod_cast h
  nlinarith [Real.pi_gt_three]
