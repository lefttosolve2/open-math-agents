import OMAStatements.S_mo_181824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have key : ∀ x, inner ℝ a x - inner ℝ b x = inner ℝ (a - b) x :=
    fun x => (inner_sub_left a b x).symm
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hne
  have hval : inner ℝ (a - b) ((‖a - b‖⁻¹ : ℝ) • (a - b)) = ‖a - b‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hnorm : ‖(‖a - b‖⁻¹ : ℝ) • (a - b)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hpos.ne'
  refine ⟨fun x => ?_, ⟨(‖a - b‖⁻¹ : ℝ) • (a - b), hnorm, ?_⟩,
    ⟨-((‖a - b‖⁻¹ : ℝ) • (a - b)), ?_, ?_⟩⟩
  · have h := key x
    constructor <;> intro h' <;> linarith
  · have h := key ((‖a - b‖⁻¹ : ℝ) • (a - b))
    linarith
  · rw [norm_neg]
    exact hnorm
  · have h := key (-((‖a - b‖⁻¹ : ℝ) • (a - b)))
    simp only [inner_neg_right] at h ⊢
    rw [hval] at h
    linarith
