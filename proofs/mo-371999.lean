import OMAStatements.S_mo_371999
import Mathlib

open OMA.S_mo_371999 in
theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have h1 : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t)
      = fun t => -(a * Real.sin t) + b * Real.cos t := by
    funext t
    have h := ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
    exact h.deriv.trans (by ring)
  have h2 : ∀ t : ℝ, deriv (fun t : ℝ => -(a * Real.sin t) + b * Real.cos t) t
      = -(a * Real.cos t) + b * -Real.sin t := by
    intro t
    have h := (((Real.hasDerivAt_sin t).const_mul a).neg).add ((Real.hasDerivAt_cos t).const_mul b)
    exact h.deriv.trans (by ring)
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [h1, h2 t]
    ring
  · simp
  · rw [h1]
    simp
