import OMAStatements.S_arxiv_2512_19421

namespace OMA.P_arxiv_2512_19421

open OMA.S_arxiv_2512_19421

private lemma mvt_rpow {β α q : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ c ∈ Set.Ioo β α, α ^ q - β ^ q = q * c ^ (q - 1) * (α - β) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ q) (Set.Icc β α) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x q (Or.inl (lt_of_lt_of_le hβ hx.1).ne')).continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo β α, HasDerivAt (fun x : ℝ => x ^ q) (q * x ^ (q - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans hβ hx.1).ne')
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ q)
    (fun x => q * x ^ (q - 1)) hβα hcont hdiff
  refine ⟨c, hc, ?_⟩
  rw [eq_div_iff (sub_pos.mpr hβα).ne'] at hmv
  linarith

theorem solution : ∀ c₁ c₂ α β q : ℝ, 0 < c₁ → c₁ ≤ β → β ≤ α → α ≤ c₂ →
    (1 ≤ q → q * (c₁ ^ q / c₂) * (α - β) ≤ α ^ q - β ^ q ∧
      α ^ q - β ^ q ≤ q * (c₂ ^ q / c₁) * (α - β)) ∧
    (0 < q → q < 1 → q * (c₁ / c₂ ^ (2 - q)) * (α - β) ≤ α ^ q - β ^ q ∧
      α ^ q - β ^ q ≤ q * (c₂ / c₁ ^ (2 - q)) * (α - β)) := by
  intro c₁ c₂ α β q hc1 h1 h2 h3
  have hβpos : 0 < β := lt_of_lt_of_le hc1 h1
  have hc2 : 0 < c₂ := lt_of_lt_of_le hβpos (le_trans h2 h3)
  constructor
  · intro hq1
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · simp
    · obtain ⟨c, hc, heq⟩ := mvt_rpow hβpos hlt
      have hc_lo : c₁ ≤ c := le_trans h1 hc.1.le
      have hc_hi : c ≤ c₂ := le_trans hc.2.le h3
      have hc_pos : 0 < c := lt_of_lt_of_le hc1 hc_lo
      have hlo : c₁ ^ q / c₂ ≤ c ^ (q - 1) := by
        have h1' : c₁ ^ (q - 1) ≤ c ^ (q - 1) := Real.rpow_le_rpow hc1.le hc_lo (by linarith)
        have h2' : c₁ ^ q / c₂ ≤ c₁ ^ (q - 1) := by
          have hrew : c₁ ^ q = c₁ ^ (q - 1) * c₁ := by
            rw [← Real.rpow_add_one hc1.ne', sub_add_cancel]
          rw [hrew, div_le_iff₀ hc2]
          have hnn : 0 ≤ c₁ ^ (q - 1) := Real.rpow_nonneg hc1.le _
          nlinarith
        exact le_trans h2' h1'
      have hhi : c ^ (q - 1) ≤ c₂ ^ q / c₁ := by
        have h1' : c ^ (q - 1) ≤ c₂ ^ (q - 1) := Real.rpow_le_rpow hc_pos.le hc_hi (by linarith)
        have h2' : c₂ ^ (q - 1) ≤ c₂ ^ q / c₁ := by
          have hrew : c₂ ^ q = c₂ ^ (q - 1) * c₂ := by
            rw [← Real.rpow_add_one hc2.ne', sub_add_cancel]
          rw [hrew, le_div_iff₀ hc1]
          have hnn : 0 ≤ c₂ ^ (q - 1) := Real.rpow_nonneg hc2.le _
          nlinarith
        exact le_trans h1' h2'
      rw [heq]
      have hdiff : 0 ≤ α - β := sub_nonneg.mpr hlt.le
      have hq0 : 0 ≤ q := by linarith
      exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hq0) hdiff,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hq0) hdiff⟩
  · intro hq0 hq1
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · simp
    · obtain ⟨c, hc, heq⟩ := mvt_rpow hβpos hlt
      have hc_lo : c₁ ≤ c := le_trans h1 hc.1.le
      have hc_hi : c ≤ c₂ := le_trans hc.2.le h3
      have hc_pos : 0 < c := lt_of_lt_of_le hc1 hc_lo
      have hpow_eq : c ^ (q - 1) = (c ^ (1 - q))⁻¹ := by
        rw [← Real.rpow_neg hc_pos.le]; congr 1; ring
      have hlo : c₁ / c₂ ^ (2 - q) ≤ c ^ (q - 1) := by
        have h1' : c ^ (1 - q) ≤ c₂ ^ (1 - q) := Real.rpow_le_rpow hc_pos.le hc_hi (by linarith)
        have h2' : (c₂ ^ (1 - q))⁻¹ ≤ (c ^ (1 - q))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hc_pos _) h1'
        have h3' : c₁ / c₂ ^ (2 - q) ≤ (c₂ ^ (1 - q))⁻¹ := by
          have hrew : c₂ ^ (2 - q) = c₂ * c₂ ^ (1 - q) := by
            rw [← Real.rpow_one_add' hc2.le (by linarith)]
            congr 1; ring
          rw [hrew, div_le_iff₀ (mul_pos hc2 (Real.rpow_pos_of_pos hc2 _)),
            mul_comm c₂, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc2 _).ne', one_mul]
          linarith
        rw [hpow_eq]
        exact le_trans h3' h2'
      have hhi : c ^ (q - 1) ≤ c₂ / c₁ ^ (2 - q) := by
        have h1' : c₁ ^ (1 - q) ≤ c ^ (1 - q) := Real.rpow_le_rpow hc1.le hc_lo (by linarith)
        have h2' : (c ^ (1 - q))⁻¹ ≤ (c₁ ^ (1 - q))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hc1 _) h1'
        have h3' : (c₁ ^ (1 - q))⁻¹ ≤ c₂ / c₁ ^ (2 - q) := by
          have hrew : c₁ ^ (2 - q) = c₁ * c₁ ^ (1 - q) := by
            rw [← Real.rpow_one_add' hc1.le (by linarith)]
            congr 1; ring
          rw [hrew, le_div_iff₀ (mul_pos hc1 (Real.rpow_pos_of_pos hc1 _)),
            mul_comm c₁, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc1 _).ne', one_mul]
          linarith
        rw [hpow_eq]
        exact le_trans h2' h3'
      rw [heq]
      have hdiff : 0 ≤ α - β := sub_nonneg.mpr hlt.le
      exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hq0.le) hdiff,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hq0.le) hdiff⟩

end OMA.P_arxiv_2512_19421

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := OMA.P_arxiv_2512_19421.solution
