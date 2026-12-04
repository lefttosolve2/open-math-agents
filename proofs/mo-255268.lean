import OMAStatements.S_mo_255268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have h4 : (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t) ^ 4) = 3 * Real.pi / 4 := by
    have h := integral_cos_pow (a := 0) (b := 2 * Real.pi) 2
    have h2 := integral_cos_sq (a := 0) (b := 2 * Real.pi)
    rw [h2] at h
    simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero] at h
    norm_num at h
    rw [h]
    ring
  refine ⟨h4, ?_⟩
  intro C hC
  rw [h4] at hC
  have hpi := Real.pi_pos
  by_contra hlt
  push_neg at hlt
  nlinarith
