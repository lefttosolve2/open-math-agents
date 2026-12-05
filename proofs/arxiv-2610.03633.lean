import OMAStatements.S_arxiv_2610_03633
import Mathlib

open scoped InnerProductSpace NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ htpos hmono hL y₀ yt hy₀ hyt a a' ha ha'
  have key : ∀ y z, μ * ‖y - z‖ ≤ ‖gy y - gy z‖ := by
    intro y z
    have h1 := hmono y z
    have h2 : ⟪gy y - gy z, y - z⟫_ℝ ≤ ‖gy y - gy z‖ * ‖y - z‖ := real_inner_le_norm _ _
    by_cases h0 : ‖y - z‖ = 0
    · rw [h0]; simp
    · have hpos : 0 < ‖y - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h3 : μ * ‖y - z‖ * ‖y - z‖ ≤ ‖gy y - gy z‖ * ‖y - z‖ := by nlinarith
      exact le_of_mul_le_mul_right h3 hpos
  have hg : ∀ b, gy (yt b) = -(t • b) := fun b => eq_neg_of_add_eq_zero_left (hyt b)
  have h1 : ‖yt a - y₀‖ ≤ t * Cf / μ := by
    have h := key (yt a) y₀
    rw [hg, hy₀, sub_zero, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at h
    rw [le_div_iff₀ hμ]
    have h' := mul_le_mul_of_nonneg_left ha htpos.le
    linarith
  have h2 : ‖yt a - yt a'‖ ≤ (t / μ) * ‖a - a'‖ := by
    have h := key (yt a) (yt a')
    rw [hg, hg] at h
    have e : -(t • a) - -(t • a') = -(t • (a - a')) := by rw [smul_sub]; abel
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  intro hfun
  refine ⟨h1, h2, ?_⟩
  show ‖(fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀))‖ ≤ _
  have e3 : (fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀))
      = t⁻¹ • (gx (yt a) - gx (yt a')) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
  have hlip := hL.dist_le_mul (yt a) (yt a')
  rw [dist_eq_norm, dist_eq_norm] at hlip
  rw [e3, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have h4 : ‖gx (yt a) - gx (yt a')‖ ≤ (L : ℝ) * ((t / μ) * ‖a - a'‖) :=
    hlip.trans (mul_le_mul_of_nonneg_left h2 hL0)
  calc t⁻¹ * ‖gx (yt a) - gx (yt a')‖
      ≤ t⁻¹ * ((L : ℝ) * ((t / μ) * ‖a - a'‖)) :=
        mul_le_mul_of_nonneg_left h4 (inv_pos.mpr htpos).le
    _ = (L : ℝ) / μ * ‖a - a'‖ := by
        field_simp
