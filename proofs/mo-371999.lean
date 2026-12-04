import OMAStatements.S_mo_371999
import Mathlib

-- Problem: About solutions of Klein-Gordon equation
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Differentiate a cos t + b sin t twice.

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have h1 : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t)
      = fun t => a * (-Real.sin t) + b * Real.cos t := by
    funext t
    exact (((Real.hasDerivAt_cos t).const_mul a).add
      ((Real.hasDerivAt_sin t).const_mul b)).deriv
  have h2 : ∀ t, deriv (fun t : ℝ => a * (-Real.sin t) + b * Real.cos t) t
      = a * (-Real.cos t) + b * (-Real.sin t) := by
    intro t
    exact ((((Real.hasDerivAt_sin t).neg).const_mul a).add
      ((Real.hasDerivAt_cos t).const_mul b)).deriv
  refine ⟨fun t => ?_, by simp, ?_⟩
  · rw [h1, h2]
    ring
  · rw [h1]
    simp
