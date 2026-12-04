import OMAStatements.S_mo_396623
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t hφ0 hφ hD hx hint
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s => φ (x s, t - s)) (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have h2 : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hc : HasDerivAt (fun s : ℝ => (x s, t - s)) (f (x s) + g (x s), (-1 : ℝ)) s :=
      (hx s hs).prodMk h2
    have hcomp := (hφ (x s, t - s)).comp_hasDerivAt s hc
    have heq : D (x s, t - s) (f (x s) + g (x s), (-1 : ℝ))
        = D (x s, t - s) (g (x s), 0) := by
      have hsplit : ((f (x s) + g (x s), (-1 : ℝ)) : E × ℝ)
          = (f (x s), 0) + (g (x s), 0) - (0, 1) := by
        simp [Prod.ext_iff]
      rw [hsplit, map_sub, map_add, hD]
      abel
    exact hcomp.congr_deriv heq
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hI]
  simp [hφ0]
