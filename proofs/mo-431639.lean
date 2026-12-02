import OMAStatements.S_mo_431639
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have h1 : deriv (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t)) = fun t => a*lam*Real.exp (lam*t) - b*lam*Real.exp (-lam*t) := by
    funext t
    have h : HasDerivAt (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t)) (a*lam*Real.exp (lam*t) - b*lam*Real.exp (-lam*t)) t := by
      have e1 := ((hasDerivAt_id t).const_mul lam).exp.const_mul a
      have e2 := ((hasDerivAt_id t).const_mul (-lam)).exp.const_mul b
      refine (e1.add e2).congr_deriv ?_
      simp only [id]; ring
    exact h.deriv
  have h2 : HasDerivAt (fun t : ℝ => a*lam*Real.exp (lam*t) - b*lam*Real.exp (-lam*t)) (a*lam*(Real.exp (lam*x)*lam) - b*lam*(Real.exp (-lam*x)*(-lam))) x := by
    have e1 := ((hasDerivAt_id x).const_mul lam).exp.const_mul (a*lam)
    have e2 := ((hasDerivAt_id x).const_mul (-lam)).exp.const_mul (b*lam)
    refine (e1.sub e2).congr_deriv ?_
    simp only [id]; ring
  rw [h1, h2.deriv]
  ring
