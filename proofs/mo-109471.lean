import OMAStatements.S_mo_109471
import Mathlib

open scoped TensorProduct ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb v
  have hb2 : ‖b‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hv : inner ℝ b v = c := by
    simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨hv, fun hx => ?_⟩
  have h0 : inner ℝ v (x - v) = 0 := by
    rw [inner_sub_right]
    have e1 : inner ℝ v x = (c/‖b‖^2) * inner ℝ b x := by
      simp only [v]; rw [real_inner_smul_left]
    have e2 : inner ℝ v v = (c/‖b‖^2) * inner ℝ b v := by
      simp only [v]; rw [real_inner_smul_left]
    rw [e1, e2, hx, hv, sub_self]
  have hsum := norm_add_sq_real v (x - v)
  have hx' : v + (x - v) = x := by abel
  rw [hx'] at hsum
  rw [hsum, h0]
  ring
