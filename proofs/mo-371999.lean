import OMAStatements.S_mo_371999
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have h1 : ∀ t, HasDerivAt (fun t => a * Real.cos t + b * Real.sin t) (-a * Real.sin t + b * Real.cos t) t :=
    fun t => (((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)).congr_deriv (by ring)
  have h2 : ∀ t, HasDerivAt (fun t => -a * Real.sin t + b * Real.cos t) (-a * Real.cos t - b * Real.sin t) t :=
    fun t => (((Real.hasDerivAt_sin t).const_mul (-a)).add ((Real.hasDerivAt_cos t).const_mul b)).congr_deriv (by ring)
  have d1 : deriv (fun t => a * Real.cos t + b * Real.sin t) = fun t => -a * Real.sin t + b * Real.cos t :=
    funext fun t => (h1 t).deriv
  refine ⟨fun t => ?_, by simp, ?_⟩
  · rw [d1, (h2 t).deriv]
    ring
  · rw [d1]
    simp
