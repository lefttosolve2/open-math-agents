import OMAStatements.S_arxiv_2512_02641
import Mathlib

/-!
Let `D = s t₁ + (1 - s) t₂ > 0`.
* If `s t₁ ≤ (2 s - 1) t₂`, the minimum is `s / t₂`: it is the value at `b₁ = 0`, `b₂ = 1 / t₂`,
  and `t₂ (s b₂ + (2 s - 1) b₁) = s + b₁ ((2 s - 1) t₂ - s t₁) ≥ s` for every admissible pair.
* Otherwise the minimum is `s² / D`: it is the value at `b₁ = s / D`, `b₂ = (1 - s) / D`, and for
  every admissible pair with maximum `m` one has
  `m D = m (s t₁ - (2 s - 1) t₂) + m s t₂ ≥ s b₁ (s t₁ - (2 s - 1) t₂) + (s b₂ + (2 s - 1) b₁) s t₂
  = s² (t₁ b₁ + t₂ b₂) = s²`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02641.main := by
  intro s t₁ t₂ hs1 hs2 ht1 ht2
  have hs0 : 0 < s := by linarith
  have hD : 0 < s * t₁ + (1 - s) * t₂ := by
    have h1 := mul_pos hs0 ht1
    have h2 := mul_pos (by linarith : (0 : ℝ) < 1 - s) ht2
    linarith
  rcases le_total (s * t₁) ((2 * s - 1) * t₂) with hc | hc
  · have hmin : min (s / t₂) (s ^ 2 / (s * t₁ + (1 - s) * t₂)) = s / t₂ := by
      apply min_eq_left
      rw [div_le_div_iff₀ ht2 hD]
      nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hc)]
    rw [hmin]
    constructor
    · show ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ t₁ * b₁ + t₂ * b₂ = 1 ∧
        s / t₂ = max (s * b₁) (s * b₂ + (2 * s - 1) * b₁)
      refine ⟨0, 1 / t₂, le_refl 0, by positivity, ?_, ?_⟩
      · rw [mul_zero, zero_add, mul_one_div_cancel ht2.ne']
      · rw [mul_zero, mul_zero, add_zero,
          max_eq_right (show (0 : ℝ) ≤ s * (1 / t₂) by positivity)]
        ring
    · rintro a ⟨b₁, b₂, hb1, hb2, hsum, rfl⟩
      refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ ht2]
      have hs' : s * (t₁ * b₁ + t₂ * b₂) = s := by rw [hsum, mul_one]
      nlinarith [mul_nonneg hb1 (sub_nonneg.mpr hc)]
  · have hmin : min (s / t₂) (s ^ 2 / (s * t₁ + (1 - s) * t₂))
        = s ^ 2 / (s * t₁ + (1 - s) * t₂) := by
      apply min_eq_right
      rw [div_le_div_iff₀ hD ht2]
      nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hc)]
    rw [hmin]
    constructor
    · show ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ t₁ * b₁ + t₂ * b₂ = 1 ∧
        s ^ 2 / (s * t₁ + (1 - s) * t₂) = max (s * b₁) (s * b₂ + (2 * s - 1) * b₁)
      have hD' := hD.ne'
      refine ⟨s / (s * t₁ + (1 - s) * t₂), (1 - s) / (s * t₁ + (1 - s) * t₂),
        div_nonneg hs0.le hD.le, div_nonneg (by linarith) hD.le, ?_, ?_⟩
      · linear_combination mul_inv_cancel₀ hD'
      · have e1 : s * (s / (s * t₁ + (1 - s) * t₂)) = s ^ 2 / (s * t₁ + (1 - s) * t₂) := by
          ring
        have e2 : s * ((1 - s) / (s * t₁ + (1 - s) * t₂))
            + (2 * s - 1) * (s / (s * t₁ + (1 - s) * t₂))
            = s ^ 2 / (s * t₁ + (1 - s) * t₂) := by
          ring
        rw [e1, e2, max_self]
    · rintro a ⟨b₁, b₂, hb1, hb2, hsum, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, m = max (s * b₁) (s * b₂ + (2 * s - 1) * b₁) := ⟨_, rfl⟩
      have h₁ : s * b₁ ≤ m := by
        rw [hm]
        exact le_max_left _ _
      have h₂ : s * b₂ + (2 * s - 1) * b₁ ≤ m := by
        rw [hm]
        exact le_max_right _ _
      rw [← hm, div_le_iff₀ hD]
      have hs' : s ^ 2 * (t₁ * b₁ + t₂ * b₂) = s ^ 2 := by rw [hsum, mul_one]
      nlinarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hc),
        mul_le_mul_of_nonneg_right h₂ (mul_nonneg hs0.le ht2.le)]
