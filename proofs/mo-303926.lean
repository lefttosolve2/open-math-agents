import OMAStatements.S_mo_303926
import Mathlib

open OMA.S_mo_303926 in
theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  refine ⟨?_, ?_, ?_⟩
  · have e : f a b = fun x => a * Real.cos x + b * Real.sin x := by
      funext x; rfl
    rw [e]
    exact (((Real.hasDerivAt_cos t).const_mul a).add
      ((Real.hasDerivAt_sin t).const_mul b)).congr_deriv (by unfold fp; ring)
  · have e : fp a b = fun x => -a * Real.sin x + b * Real.cos x := by
      funext x; rfl
    rw [e]
    exact (((Real.hasDerivAt_sin t).const_mul (-a)).add
      ((Real.hasDerivAt_cos t).const_mul b)).congr_deriv (by unfold f; ring)
  · unfold f fp
    linear_combination (-(a^2+b^2)) * Real.sin_sq_add_cos_sq t
