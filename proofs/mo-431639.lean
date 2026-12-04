import OMAStatements.S_mo_431639
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t))
      (a * (Real.exp (lam*t) * lam) + b * (Real.exp (-lam*t) * (-lam))) t := fun t =>
    ((((hasDerivAt_id t).const_mul lam).exp.const_mul a).add
      (((hasDerivAt_id t).const_mul (-lam)).exp.const_mul b)).congr_deriv (by simp)
  have hd : deriv (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t))
      = fun t => a * (Real.exp (lam*t) * lam) + b * (Real.exp (-lam*t) * (-lam)) := funext fun t => (h1 t).deriv
  have h2 : HasDerivAt (fun t => a * (Real.exp (lam*t) * lam) + b * (Real.exp (-lam*t) * (-lam)))
      (a * (Real.exp (lam*x) * lam * lam) + b * (Real.exp (-lam*x) * (-lam) * (-lam))) x :=
    (((((hasDerivAt_id x).const_mul lam).exp.mul_const lam).const_mul a).add
      ((((hasDerivAt_id x).const_mul (-lam)).exp.mul_const (-lam)).const_mul b)).congr_deriv (by simp)
  rw [hd, h2.deriv]
  ring
