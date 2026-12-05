import OMAStatements.S_mo_109471
import Mathlib

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  let v : H := (c / ‖b‖ ^ 2) • b
  have hn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
  have hv : inner ℝ b v = c := by
    change inner ℝ b ((c / ‖b‖ ^ 2) • b) = c
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn]
  refine ⟨hv, ?_⟩
  intro hx
  change ‖x‖ ^ 2 = ‖v‖ ^ 2 + ‖x - v‖ ^ 2
  have he : inner ℝ x v = inner ℝ v v := by
    rw [real_inner_comm v x]
    change inner ℝ ((c / ‖b‖ ^ 2) • b) x = inner ℝ ((c / ‖b‖ ^ 2) • b) v
    rw [real_inner_smul_left, real_inner_smul_left, hx, hv]
  rw [← real_inner_self_eq_norm_sq (x-v), real_inner_sub_sub_self, he,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
