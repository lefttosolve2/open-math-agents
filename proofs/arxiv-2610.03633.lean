import OMAStatements.S_arxiv_2610_03633
import Mathlib

/-!
Strong monotonicity and Cauchy-Schwarz give `μ * ‖y - z‖ ≤ ‖gy y - gy z‖`. The stationarity
equations say `gy (yt b) = -(t • b)` and `gy y₀ = 0`, which gives the first two bounds, and the
third follows from the second and the Lipschitz bound on `gx`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht hmono hL y₀ yt hy0 hyt a a' ha _ hT
  have key : ∀ y z : Y, μ * ‖y - z‖ ≤ ‖gy y - gy z‖ := by
    intro y z
    have h3 : μ * ‖y - z‖ ^ 2 ≤ ‖gy y - gy z‖ * ‖y - z‖ :=
      le_trans (hmono y z) (real_inner_le_norm (gy y - gy z) (y - z))
    by_contra hc
    have hc' : ‖gy y - gy z‖ < μ * ‖y - z‖ := not_le.mp hc
    have hpos : 0 < ‖y - z‖ := by
      by_contra hn
      have h0 : ‖y - z‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
      rw [h0, mul_zero] at hc'
      exact absurd hc' (not_lt.mpr (norm_nonneg _))
    nlinarith [mul_lt_mul_of_pos_right hc' hpos]
  have hg : ∀ b : Y, gy (yt b) = -(t • b) := fun b => eq_neg_of_add_eq_zero_left (hyt b)
  have h1 : μ * ‖yt a - y₀‖ ≤ t * ‖a‖ := by
    have h := key (yt a) y₀
    rw [hy0, sub_zero, hg a, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
    exact h
  have h2 : μ * ‖yt a - yt a'‖ ≤ t * ‖a - a'‖ := by
    have h := key (yt a) (yt a')
    have e : -(t • a) - -(t • a') = -(t • (a - a')) := by
      rw [smul_sub]
      abel
    rw [hg a, hg a', e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
    exact h
  have c2 : ‖yt a - yt a'‖ ≤ t / μ * ‖a - a'‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  refine ⟨?_, c2, ?_⟩
  · rw [le_div_iff₀ hμ]
    nlinarith [mul_le_mul_of_nonneg_left ha ht.le]
  · have e3 : hT a - hT a' = t⁻¹ • (gx (yt a) - gx (yt a')) := by
      show fx + t⁻¹ • (gx (yt a) - gx y₀) - (fx + t⁻¹ • (gx (yt a') - gx y₀)) = _
      rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    have hlip : ‖gx (yt a) - gx (yt a')‖ ≤ (L : ℝ) * ‖yt a - yt a'‖ := by
      have h := hL.dist_le_mul (yt a) (yt a')
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    rw [e3, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    calc t⁻¹ * ‖gx (yt a) - gx (yt a')‖ ≤ t⁻¹ * ((L : ℝ) * (t / μ * ‖a - a'‖)) :=
          mul_le_mul_of_nonneg_left
            (le_trans hlip (mul_le_mul_of_nonneg_left c2 L.coe_nonneg)) (inv_pos.mpr ht).le
      _ = (L : ℝ) / μ * ‖a - a'‖ := by
          linear_combination ((L : ℝ) * μ⁻¹ * ‖a - a'‖) * hti
