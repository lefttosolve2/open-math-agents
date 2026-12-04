import OMAStatements.S_mo_304445
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  have hd : HasDerivAt (fun s : ℂ => 2 * riemannZeta (2 * s)) (2 * (deriv riemannZeta 0 * 2)) 0 := by
    have h1 : HasDerivAt riemannZeta (deriv riemannZeta 0) (2 * 0) := by
      rw [mul_zero]; exact (differentiableAt_riemannZeta zero_ne_one).hasDerivAt
    have h2 : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
    exact (h1.comp (0 : ℂ) h2).const_mul (2 : ℂ)
  intro h
  rw [hd.deriv, deriv_riemannZeta_zero] at h
  have e : -(2 * (-Complex.log (2 * Real.pi) / 2 * 2)) = ((2 : ℕ) : ℂ) * Complex.log (2 * Real.pi) := by
    push_cast; ring
  have hne : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast this.ne'
  rw [e, Complex.exp_nat_mul, Complex.exp_log hne] at h
  have h' : (2 * Real.pi) ^ 2 = 2 * Real.pi := by exact_mod_cast h
  nlinarith [Real.pi_gt_three]
