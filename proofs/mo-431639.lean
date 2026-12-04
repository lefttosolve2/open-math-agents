import OMAStatements.S_mo_431639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have e1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (lam * t)) (Real.exp (lam * t) * lam) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul lam).exp
    simpa using h
  have e2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-lam * t))
      (Real.exp (-lam * t) * (-lam)) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul (-lam)).exp
    simpa using h
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a * Real.exp (lam * t) + b * Real.exp (-lam * t))
      (a * (Real.exp (lam * t) * lam) + b * (Real.exp (-lam * t) * (-lam))) t := fun t =>
    ((e1 t).const_mul a).add ((e2 t).const_mul b)
  have hd : deriv (fun t : ℝ => a * Real.exp (lam * t) + b * Real.exp (-lam * t))
      = fun t => a * (Real.exp (lam * t) * lam) + b * (Real.exp (-lam * t) * (-lam)) :=
    funext fun t => (h1 t).deriv
  have h2 : HasDerivAt (fun t : ℝ => a * (Real.exp (lam * t) * lam)
        + b * (Real.exp (-lam * t) * (-lam)))
      (a * (Real.exp (lam * x) * lam * lam) + b * (Real.exp (-lam * x) * (-lam) * (-lam))) x :=
    (((e1 x).mul_const lam).const_mul a).add (((e2 x).mul_const (-lam)).const_mul b)
  rw [hd, h2.deriv]
  ring
