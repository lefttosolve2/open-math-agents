import OMAStatements.S_arxiv_2506_09840
import Mathlib

/-!
Write s = sin θ > 0, c = cos θ / s and t = ⟪e, x⟫ ≤ 0. The gauge equation says
√(‖x‖² + c²t²) = r s + c t, and the sphere equation says ‖x‖² - 2 r cos θ t + r² cos² θ = r².
Squaring the first gives the second (using s c = cos θ and sin² + cos² = 1). Conversely, the
sphere equation and Cauchy–Schwarz (t² ≤ ‖x‖²) give t ≥ r cos θ - r, from which r s + c t ≥ 0,
so the square root can be taken back.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09840.main := by
  intro n e he θ hθ0 hθπ r hr
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hco1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have alg : ∀ N t c : ℝ, c * Real.sin θ = Real.cos θ → t ≤ 0 → t ^ 2 ≤ N → 0 ≤ N →
      ((√(N + c ^ 2 * t ^ 2) - c * t) / Real.sin θ = r ↔
        N - 2 * (r * Real.cos θ * t) + (r * Real.cos θ) ^ 2 = r ^ 2) := by
    intro N t c hcs ht hCS hN0
    rw [div_eq_iff hs.ne', sub_eq_iff_eq_add]
    constructor
    · intro h
      have hQ : N + c ^ 2 * t ^ 2 = (r * Real.sin θ + c * t) ^ 2 := by
        rw [← h, Real.sq_sqrt (add_nonneg hN0 (by positivity))]
      linear_combination hQ + 2 * r * t * hcs + r ^ 2 * hsc
    · intro h
      have hsq : (t - r * Real.cos θ) ^ 2 ≤ r ^ 2 := by nlinarith
      have hT : r * Real.cos θ - r ≤ t := by nlinarith
      have hpos' : 0 ≤ r * Real.sin θ ^ 2 + Real.cos θ * t := by
        rcases le_total 0 (Real.cos θ) with hco | hco
        · have hsc' : r * Real.sin θ ^ 2 + r * Real.cos θ ^ 2 = r := by
            linear_combination r * hsc
          nlinarith [mul_le_mul_of_nonneg_left hT hco, mul_nonneg hr.le (sub_nonneg.mpr hco1)]
        · have h1 : 0 ≤ Real.cos θ * t := mul_nonneg_of_nonpos_of_nonpos hco ht
          have h2 : 0 ≤ r * Real.sin θ ^ 2 := mul_nonneg hr.le (sq_nonneg _)
          linarith
      have hmul : Real.sin θ * (r * Real.sin θ + c * t) = r * Real.sin θ ^ 2 + Real.cos θ * t := by
        linear_combination t * hcs
      have hpos : 0 ≤ r * Real.sin θ + c * t := by nlinarith
      rw [← Real.sqrt_sq hpos]
      congr 1
      linear_combination h - r ^ 2 * hsc - 2 * r * t * hcs
  ext x
  refine and_congr_right fun ht => ?_
  have h0 : |⟪e, x⟫_ℝ| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm e x
    rwa [he, one_mul] at this
  have h1 := abs_le.mp h0
  have hCS : ⟪e, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [h1.1, h1.2, norm_nonneg x]
  have hN : ‖x - (r * Real.cos θ) • e‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * (r * Real.cos θ * ⟪e, x⟫_ℝ) + (r * Real.cos θ) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e x, norm_smul, he, mul_one,
      Real.norm_eq_abs, sq_abs]
  rw [OMA.S_arxiv_2506_09840.dualGauge, ← sq_eq_sq₀ (norm_nonneg _) hr.le, hN]
  exact alg _ _ _ (div_mul_cancel₀ _ hs.ne') ht hCS (sq_nonneg _)
