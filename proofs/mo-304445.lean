import OMAStatements.S_mo_304445
open OMA.S_mo_304445
namespace OMAAux_S_mo_304445

theorem main_aux : ¬ (Complex.exp (-(deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0)) = 2 * Real.pi) := by
  intro h
  have d : deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0 = -(2 * (Real.log (2 * Real.pi) : ℂ)) := by
    have hz : DifferentiableAt ℂ riemannZeta (2 * 0) :=
      differentiableAt_riemannZeta (by norm_num)
    have h1 : HasDerivAt (fun s : ℂ => riemannZeta (2 * s)) (deriv riemannZeta (2 * 0) * 2) 0 := by
      have hm : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
        have := (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
        simpa using this
      exact HasDerivAt.comp (h₂ := riemannZeta) (h := fun s : ℂ => 2 * s) 0 hz.hasDerivAt hm
    rw [(h1.const_mul (2 : ℂ)).deriv, mul_zero, deriv_riemannZeta_zero]
    have e : Complex.log (2 * Real.pi) = (Real.log (2 * Real.pi) : ℂ) := by
      rw [Complex.ofReal_log (by positivity)]
      push_cast
      rfl
    rw [e]
    ring
  rw [d, neg_neg] at h
  have e2 : Complex.exp (2 * (Real.log (2 * Real.pi) : ℂ)) = ((2 * Real.pi) ^ 2 : ℝ) := by
    rw [two_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity), ← Complex.ofReal_mul, ← pow_two]
  rw [e2] at h
  have h' : (2 * Real.pi) ^ 2 = 2 * Real.pi := by exact_mod_cast h
  nlinarith [Real.pi_gt_three]
end OMAAux_S_mo_304445

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by exact @OMAAux_S_mo_304445.main_aux
