import OMAStatements.S_mo_303926
import Mathlib

/-!
Differentiate a cos t + b sin t and -a sin t + b cos t termwise; the identity is
-(a^2+b^2)(sin^2 t + cos^2 t) = -(a^2+b^2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  refine ⟨?_, ?_, ?_⟩
  · show HasDerivAt (fun y => a * Real.cos y + b * Real.sin y) _ t
    exact (((Real.hasDerivAt_cos t).const_mul a).add
      ((Real.hasDerivAt_sin t).const_mul b)).congr_deriv
      (by unfold OMA.S_mo_303926.fp; ring)
  · show HasDerivAt (fun y => -a * Real.sin y + b * Real.cos y) _ t
    exact (((Real.hasDerivAt_sin t).const_mul (-a)).add
      ((Real.hasDerivAt_cos t).const_mul b)).congr_deriv
      (by unfold OMA.S_mo_303926.f; ring)
  · unfold OMA.S_mo_303926.f OMA.S_mo_303926.fp
    linear_combination (-(a ^ 2 + b ^ 2)) * Real.sin_sq_add_cos_sq t
