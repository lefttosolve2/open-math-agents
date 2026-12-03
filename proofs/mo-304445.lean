import OMAStatements.S_mo_304445
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  intro h
  have hd : HasDerivAt (fun s : ℂ => 2 * riemannZeta (2 * s)) (2 * (deriv riemannZeta 0 * 2)) 0 := by
    have h1 : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul 2
    have h2 : HasDerivAt riemannZeta (deriv riemannZeta 0) (2 * 0) := by
      simpa using (differentiableAt_riemannZeta (s := 0) zero_ne_one).hasDerivAt
    exact (h2.comp 0 h1).const_mul 2
  rw [hd.deriv, deriv_riemannZeta_zero] at h
  have hpos : (0:ℝ) < 2 * Real.pi := by positivity
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hpos.le).symm
  rw [hlog] at h
  have h3 : -(2 * (-((Real.log (2 * Real.pi) : ℝ) : ℂ) / 2 * 2)) = (((2 * Real.log (2 * Real.pi)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h3, ← Complex.ofReal_exp] at h
  have h4 : Real.exp (2 * Real.log (2 * Real.pi)) = 2 * Real.pi := by exact_mod_cast h
  rw [show 2 * Real.log (2 * Real.pi) = Real.log (2 * Real.pi) + Real.log (2 * Real.pi) by ring,
    Real.exp_add, Real.exp_log hpos] at h4
  have := Real.pi_gt_three
  nlinarith
