import OMAStatements.S_mo_366542
import Mathlib

-- Expand the squared norm of v = <y,x> y - <y,y> x: it equals n^2 |x|^2 - n |<y,x>|^2 with n = |y|^2.
theorem OMA.solution : type_of% @OMA.S_mo_366542.main := by
  intro 𝕜 _ E _ _ _ x y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hyy : inner 𝕜 y y = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hyy0 : inner 𝕜 y y ≠ 0 := by
    rw [Ne, inner_self_eq_zero]; exact hy
  have key : ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2
      = ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖inner 𝕜 y x‖ ^ 2) := by
    rw [@norm_sub_sq 𝕜, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hyy]
    have h1 : (starRingEnd 𝕜) (inner 𝕜 y x) * (((‖y‖ ^ 2 : ℝ) : 𝕜) * inner 𝕜 y x)
        = ((‖y‖ ^ 2 * ‖inner 𝕜 y x‖ ^ 2 : ℝ) : 𝕜) := by
      have := RCLike.conj_mul (inner 𝕜 y x)
      push_cast
      rw [mul_left_comm, this]
    rw [h1, RCLike.ofReal_re, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    ring
  have gapeq : ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2
      = ‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖inner 𝕜 y x‖ ^ 2 := by
    rw [key]; field_simp
  refine ⟨?_, by positivity, ?_⟩
  · show ‖inner 𝕜 y x‖ ^ 2 + ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2 = _
    rw [gapeq]; ring
  · show 0 < ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2 ↔ _
    constructor
    · rintro hpos ⟨c, rfl⟩
      rw [inner_smul_right, mul_smul, smul_comm, sub_self] at hpos
      simp at hpos
    · intro hne
      have hv : (inner 𝕜 y x) • y - (inner 𝕜 y y) • x ≠ 0 := by
        intro h0
        apply hne
        refine ⟨(inner 𝕜 y y)⁻¹ * inner 𝕜 y x, ?_⟩
        rw [sub_eq_zero] at h0
        rw [mul_smul, h0, smul_smul, inv_mul_cancel₀ hyy0, one_smul]
      have : 0 < ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ := norm_pos_iff.mpr hv
      positivity
