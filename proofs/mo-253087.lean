import OMAStatements.S_mo_253087
import Mathlib

/-!
The sphere identity is sin² + cos² = 1 twice; the endpoint values are the values of sin and cos
at 0 and π; the second derivatives come from the derivatives of sin and cos.
-/

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have hd : ∀ c : ℝ, (fun u => deriv (fun s => Real.sin s * c) u) = fun u => Real.cos u * c := by
    intro c
    funext u
    exact ((Real.hasDerivAt_sin u).mul_const c).deriv
  have hd2 : ∀ c : ℝ, deriv (fun u => Real.cos u * c) t = -(Real.sin t * c) := by
    intro c
    rw [((Real.hasDerivAt_cos t).mul_const c).deriv]
    ring
  have hc : (fun u => deriv Real.cos u) = fun u => -Real.sin u := by
    funext u
    exact (Real.hasDerivAt_cos u).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (Real.sin t) ^ 2 * Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq t
  · simp
  · simp
  · rw [hd, hd2]
  · rw [hd, hd2]
  · rw [hc]
    exact (Real.hasDerivAt_sin t).neg.deriv
