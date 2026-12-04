import OMAStatements.S_mo_240052
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open MeasureTheory Set InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  apply b.repr.injective
  ext n
  have hint_pos : 0 < ∫ t in (0 : ℝ)..T, psi t * Real.exp (-lam n * (T - t)) := by
    apply intervalIntegral.integral_pos hT
    · exact (hc.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
    · intro t ht
      exact mul_nonneg (hp t ⟨ht.1.le, ht.2⟩).le (Real.exp_pos _).le
    · refine ⟨T / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact mul_pos (hp (T / 2) ⟨by linarith, by linarith⟩) (Real.exp_pos _)
  have h0 := hf n
  rw [inner_smul_right] at h0
  have hinner : ⟪f, b n⟫_ℝ = 0 := (mul_eq_zero.mp h0).resolve_left hint_pos.ne'
  rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  rw [real_inner_comm]
  exact hinner
