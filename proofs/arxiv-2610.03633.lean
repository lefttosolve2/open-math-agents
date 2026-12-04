import OMAStatements.S_arxiv_2610_03633
import Mathlib

open scoped InnerProductSpace NNReal

theorem quad_bound (μ c n : ℝ) (hμ : 0 < μ) (hc : 0 ≤ c) (hn : 0 ≤ n) (h : μ * n ^ 2 ≤ c * n) :
    n ≤ c / μ := by
  rw [le_div_iff₀ hμ]
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0]; simp; exact hc
  · nlinarith

theorem mono_bound {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (gy : Y → Y) (μ t : ℝ)
    (hμ : 0 < μ) (ht : 0 < t) (hmono : ∀ y z, μ * ‖y - z‖ ^ 2 ≤ ⟪gy y - gy z, y - z⟫_ℝ)
    (y z a b : Y) (hy : gy y + t • a = 0) (hz : gy z + t • b = 0) :
    ‖y - z‖ ≤ (t / μ) * ‖a - b‖ := by
  have hgy : gy y = -(t • a) := eq_neg_of_add_eq_zero_left hy
  have hgz : gy z = -(t • b) := eq_neg_of_add_eq_zero_left hz
  have h1 := hmono y z
  rw [hgy, hgz, show -(t • a) - -(t • b) = (-t) • (a - b) by module,
    real_inner_smul_left] at h1
  have h2 : -⟪a - b, y - z⟫_ℝ ≤ ‖a - b‖ * ‖y - z‖ := by
    have := abs_real_inner_le_norm (a - b) (y - z)
    linarith [neg_abs_le ⟪a - b, y - z⟫_ℝ]
  have h3 : μ * ‖y - z‖ ^ 2 ≤ (t * ‖a - b‖) * ‖y - z‖ := by nlinarith
  have := quad_bound μ (t * ‖a - b‖) ‖y - z‖ hμ (by positivity) (norm_nonneg _) h3
  calc ‖y - z‖ ≤ t * ‖a - b‖ / μ := this
    _ = (t / μ) * ‖a - b‖ := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht hmono hL y₀ yt hy0 hyt a a' ha ha' htt
  have hy0' : gy y₀ + t • (0 : Y) = 0 := by simp [hy0]
  have hb2 := mono_bound gy μ t hμ ht hmono (yt a) (yt a') a a' (hyt a) (hyt a')
  refine ⟨?_, hb2, ?_⟩
  · have := mono_bound gy μ t hμ ht hmono (yt a) y₀ a 0 (hyt a) hy0'
    rw [sub_zero] at this
    calc ‖yt a - y₀‖ ≤ (t / μ) * ‖a‖ := this
      _ ≤ (t / μ) * Cf := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = t * Cf / μ := by ring
  · show ‖(fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀))‖ ≤ _
    rw [show (fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀))
        = t⁻¹ • (gx (yt a) - gx (yt a')) by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    have hl := hL.dist_le_mul (yt a) (yt a')
    rw [dist_eq_norm, dist_eq_norm] at hl
    calc t⁻¹ * ‖gx (yt a) - gx (yt a')‖ ≤ t⁻¹ * ((L : ℝ) * ‖yt a - yt a'‖) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ t⁻¹ * ((L : ℝ) * ((t / μ) * ‖a - a'‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hb2 L.2
      _ = ((L : ℝ) / μ) * ‖a - a'‖ := by field_simp
