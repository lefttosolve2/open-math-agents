import OMAStatements.S_mo_253087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have h1 : (Real.sin t * Real.cos θ) ^ 2 + (Real.sin t * Real.sin θ) ^ 2 + Real.cos t ^ 2 = 1 := by
    have hθ := Real.sin_sq_add_cos_sq θ
    have ht := Real.sin_sq_add_cos_sq t
    calc (Real.sin t * Real.cos θ) ^ 2 + (Real.sin t * Real.sin θ) ^ 2 + Real.cos t ^ 2
        = Real.sin t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + Real.cos t ^ 2 := by ring
      _ = Real.sin t ^ 2 * 1 + Real.cos t ^ 2 := by rw [hθ]
      _ = Real.sin t ^ 2 + Real.cos t ^ 2 := by ring
      _ = 1 := ht
  have hd_sc : (fun u => deriv (fun s => Real.sin s * Real.cos θ) u) =
      fun u => Real.cos u * Real.cos θ := by
    funext u
    exact ((Real.hasDerivAt_sin u).mul_const (Real.cos θ)).deriv
  have hd_ss : (fun u => deriv (fun s => Real.sin s * Real.sin θ) u) =
      fun u => Real.cos u * Real.sin θ := by
    funext u
    exact ((Real.hasDerivAt_sin u).mul_const (Real.sin θ)).deriv
  have hd_c : deriv Real.cos = fun u => -Real.sin u := by
    funext u
    exact (Real.hasDerivAt_cos u).deriv
  refine ⟨h1, by simp, by simp, ?_, ?_, ?_⟩
  · rw [hd_sc]
    simpa using ((Real.hasDerivAt_cos t).mul_const (Real.cos θ)).deriv
  · rw [hd_ss]
    simpa using ((Real.hasDerivAt_cos t).mul_const (Real.sin θ)).deriv
  · rw [hd_c]
    exact (Real.hasDerivAt_sin t).neg.deriv
