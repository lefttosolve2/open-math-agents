import OMAStatements.S_mo_304445

-- Problem: zeta regularized Laplacian determinant of the circle
-- Upstream: formal-conjectures statements/mo-304445.lean:0 (declaration OMA.S_mo_304445.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Disproof. zeta'(0) = -log(2 pi) / 2 (Mathlib), so the derivative of s -> 2 zeta(2 s) at 0 is
-- 4 zeta'(0) = -2 log(2 pi) and the left side is exp(2 log(2 pi)) = (2 pi)^2, which is not 2 pi.

open ZetaAsymptotics in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  intro h
  have h1 : HasDerivAt riemannZeta (deriv riemannZeta 0) (2 * (0 : ℂ)) := by
    rw [mul_zero]
    exact (differentiableAt_riemannZeta zero_ne_one).hasDerivAt
  have h2 : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
  have hd : HasDerivAt (fun s : ℂ => 2 * riemannZeta (2 * s)) (2 * (deriv riemannZeta 0 * 2)) 0 :=
    (h1.comp 0 h2).const_mul 2
  rw [hd.deriv, deriv_riemannZeta_zero] at h
  have hne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [this]
  have e : -(2 * (-Complex.log (2 * Real.pi) / 2 * 2)) =
      Complex.log (2 * Real.pi) + Complex.log (2 * Real.pi) := by ring
  rw [e, Complex.exp_add, Complex.exp_log hne] at h
  have h' : (2 * Real.pi) * (2 * Real.pi) = 2 * Real.pi := by exact_mod_cast h
  nlinarith [Real.pi_gt_three]
