import OMAStatements.S_mo_328754
import Mathlib

open OMA.S_mo_328754

theorem OMA.solution : type_of% @OMA.S_mo_328754.main := by
  intro N μ a b ha hb
  have h : ∀ x, (tensor (a x) (a x)).comp (tensor (a x) (b x)) =
      tensor (a x) (b x) := by
    intro x
    apply ContinuousLinearMap.ext
    intro y
    simp [tensor, inner_smul_right, real_inner_self_eq_norm_sq, ha x]
  constructor
  · intro x
    exact ⟨h x, by rw [h x, sub_self, norm_zero]⟩
  · intro s
    have hi : (∫ x in s, (tensor (a x) (a x)).comp (tensor (a x) (b x)) ∂μ) =
        (∫ x in s, tensor (a x) (b x) ∂μ) := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall h
    exact ⟨hi, by rw [hi, sub_self, norm_zero]⟩
