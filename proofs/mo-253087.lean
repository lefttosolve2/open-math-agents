import OMAStatements.S_mo_253087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by

  intro θ t
  have h1 : (fun u => deriv (fun s => Real.sin s * Real.cos θ) u) = fun u => Real.cos u * Real.cos θ := by
    funext u
    simp
  have h2 : (fun u => deriv (fun s => Real.sin s * Real.sin θ) u) = fun u => Real.cos u * Real.sin θ := by
    funext u
    simp
  have h3 : (fun u => deriv Real.cos u) = fun u => -Real.sin u := by
    funext u
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 := Real.sin_sq_add_cos_sq t
    have e2 := Real.sin_sq_add_cos_sq θ
    have : (Real.sin t*Real.cos θ)^2 + (Real.sin t*Real.sin θ)^2 + (Real.cos t)^2
        = Real.sin t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + Real.cos t ^ 2 := by ring
    rw [this, e2]
    linarith
  · simp
  · simp
  · rw [h1]
    simp
  · rw [h2]
    simp
  · rw [h3]
    simp
