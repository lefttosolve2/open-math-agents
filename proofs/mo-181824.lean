import OMAStatements.S_mo_181824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hn : 0 < ‖a - b‖ := norm_pos_iff.mpr hne
  have key : ∀ x, (inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a-b) x) := by
    intro x; rw [inner_sub_left]; constructor <;> intro h <;> linarith
  refine ⟨key, ⟨(‖a - b‖⁻¹ : ℝ) • (a - b), ?_, ?_⟩, ⟨(-‖a - b‖⁻¹ : ℝ) • (a - b), ?_, ?_⟩⟩
  · rw [norm_smul]; simp [hn.ne']
  · rw [key, inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  · rw [norm_smul]; simp [hn.ne']
  · have h2 : 0 < inner ℝ (a - b) ((‖a - b‖⁻¹ : ℝ) • (a - b)) := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]; positivity
    have h3 : inner ℝ (a - b) ((-‖a - b‖⁻¹ : ℝ) • (a - b)) < 0 := by
      rw [inner_smul_right] at h2 ⊢; nlinarith
    rw [inner_sub_left] at h3
    linarith
