import OMAStatements.S_arxiv_2512_19421

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro c₁ c₂ α β q hc₁ hc₁β hβα hαc₂
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ (hc₁β.trans (hβα.trans hαc₂))
  have hβ_pos : 0 < β := lt_of_lt_of_le hc₁ hc₁β
  have hmvt : ∃ ξ : ℝ, c₁ ≤ ξ ∧ ξ ≤ c₂ ∧ α ^ q - β ^ q = q * ξ ^ (q - 1) * (α - β) := by
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · exact ⟨c₁, le_rfl, hc₁β.trans hαc₂, by simp⟩
    · have hcont : ContinuousOn (fun x : ℝ => x ^ q) (Set.Icc β α) := fun x hx =>
        (Real.continuousAt_rpow_const x q (Or.inl (lt_of_lt_of_le hβ_pos hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo β α, HasDerivAt (fun t : ℝ => t ^ q) (q * x ^ (q - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hβ_pos hx.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ q)
        (fun x => q * x ^ (q - 1)) hlt hcont hderiv
      have hsub_ne : α - β ≠ 0 := sub_ne_zero.mpr hlt.ne'
      refine ⟨ξ, hc₁β.trans hξ.1.le, hξ.2.le.trans hαc₂, ?_⟩
      exact ((eq_div_iff hsub_ne).mp hslope).symm
  obtain ⟨ξ, hξ1, hξ2, hdiff⟩ := hmvt
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hc₁ hξ1
  have hαβ : 0 ≤ α - β := sub_nonneg.mpr hβα
  have hc1_le_c2 : c₁ ≤ c₂ := hc₁β.trans (hβα.trans hαc₂)
  constructor
  · intro hq1
    have hq_nonneg : 0 ≤ q := by linarith
    have hq1_nonneg : 0 ≤ q - 1 := by linarith
    have hlow : c₁ ^ q / c₂ ≤ ξ ^ (q - 1) := by
      calc c₁ ^ q / c₂ ≤ c₁ ^ q / c₁ :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hc₁.le q) hc₁ hc1_le_c2
        _ = c₁ ^ (q - 1) := by rw [Real.rpow_sub hc₁, Real.rpow_one]
        _ ≤ ξ ^ (q - 1) := Real.rpow_le_rpow hc₁.le hξ1 hq1_nonneg
    have hhigh : ξ ^ (q - 1) ≤ c₂ ^ q / c₁ := by
      calc ξ ^ (q - 1) ≤ c₂ ^ (q - 1) := Real.rpow_le_rpow hξ_pos.le hξ2 hq1_nonneg
        _ = c₂ ^ q / c₂ := by rw [Real.rpow_sub hc₂, Real.rpow_one]
        _ ≤ c₂ ^ q / c₁ :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hc₂.le q) hc₁ hc1_le_c2
    rw [hdiff]
    constructor
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hq_nonneg) hαβ
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhigh hq_nonneg) hαβ
  · intro hq0 hq1
    have hq1_nonpos : q - 1 ≤ 0 := by linarith
    have hlow : c₁ / c₂ ^ (2 - q) ≤ ξ ^ (q - 1) := by
      calc c₁ / c₂ ^ (2 - q) ≤ c₂ / c₂ ^ (2 - q) :=
            div_le_div_of_nonneg_right hc1_le_c2 (Real.rpow_nonneg hc₂.le _)
        _ = c₂ ^ (q - 1) := by
            have h1 : c₂ / c₂ ^ (2 - q) = c₂ ^ (1 : ℝ) / c₂ ^ (2 - q) := by rw [Real.rpow_one]
            rw [h1, ← Real.rpow_sub hc₂]
            congr 1; ring
        _ ≤ ξ ^ (q - 1) := Real.rpow_le_rpow_of_nonpos hξ_pos hξ2 hq1_nonpos
    have hhigh : ξ ^ (q - 1) ≤ c₂ / c₁ ^ (2 - q) := by
      calc ξ ^ (q - 1) ≤ c₁ ^ (q - 1) := Real.rpow_le_rpow_of_nonpos hc₁ hξ1 hq1_nonpos
        _ = c₁ / c₁ ^ (2 - q) := by
            have h1 : c₁ / c₁ ^ (2 - q) = c₁ ^ (1 : ℝ) / c₁ ^ (2 - q) := by rw [Real.rpow_one]
            rw [h1, ← Real.rpow_sub hc₁]
            congr 1; ring
        _ ≤ c₂ / c₁ ^ (2 - q) :=
            div_le_div_of_nonneg_right hc1_le_c2 (Real.rpow_nonneg hc₁.le _)
    rw [hdiff]
    constructor
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hq0.le) hαβ
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhigh hq0.le) hαβ
