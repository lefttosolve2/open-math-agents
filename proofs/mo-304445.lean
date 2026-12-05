import OMAStatements.S_mo_304445

namespace OMA.P_mo_304445

open OMA.S_mo_304445

theorem disproof : ¬ (Complex.exp (-(deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0)) = 2 * Real.pi) := by
  have hdiff : DifferentiableAt ℂ riemannZeta 0 :=
    differentiableAt_riemannZeta (by norm_num)
  have hcomp : HasDerivAt (fun s : ℂ => riemannZeta (2 * s)) (deriv riemannZeta 0 * 2) 0 := by
    have h2 : HasDerivAt (fun s : ℂ => (2 : ℂ) * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
    have hζ : HasDerivAt riemannZeta (deriv riemannZeta 0) ((2 : ℂ) * 0) := by
      simpa using hdiff.hasDerivAt
    exact hζ.comp 0 h2
  have hmul : HasDerivAt (fun s : ℂ => 2 * riemannZeta (2 * s))
      (2 * (deriv riemannZeta 0 * 2)) 0 :=
    hcomp.const_mul 2
  have hderiv : deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0 =
      -2 * Complex.log (2 * (Real.pi : ℂ)) := by
    rw [hmul.deriv, deriv_riemannZeta_zero]
    ring
  have hexp : Complex.exp (-(deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0)) =
      (2 * (Real.pi : ℂ)) ^ 2 := by
    rw [hderiv, neg_mul, neg_neg, two_mul, Complex.exp_add, ← sq]
    have hne : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [Complex.exp_log hne]
  intro hEq
  rw [hexp] at hEq
  have hre := congrArg Complex.re hEq
  have hlhs : ((2 * (Real.pi : ℂ)) ^ 2).re = (2 * Real.pi) ^ 2 := by
    norm_cast
  have hrhs : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by
    norm_cast
  rw [hlhs, hrhs] at hre
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

end OMA.P_mo_304445

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := OMA.P_mo_304445.disproof
