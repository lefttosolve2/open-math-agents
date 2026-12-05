import OMAStatements.S_mo_304445
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  intro h
  have hd : deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0
      = ((-(2 * Real.log (2 * Real.pi)) : ℝ) : ℂ) := by
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    simp only [mul_zero, deriv_riemannZeta_zero, smul_eq_mul]
    have e : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by positivity)]
      push_cast
      rfl
    rw [e]
    push_cast
    ring
  rw [hd] at h
  have h2 : Complex.exp (-((-(2 * Real.log (2 * Real.pi)) : ℝ) : ℂ))
      = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    congr 1
    rw [neg_neg, two_mul, Real.exp_add, Real.exp_log (by positivity)]
    ring
  rw [h2] at h
  have h3 : (2 * Real.pi) ^ 2 = 2 * Real.pi := by exact_mod_cast h
  nlinarith [Real.pi_gt_three]
