import OMAStatements.S_mo_316075

open MeasureTheory Filter Topology OMA.S_mo_316075

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  refine squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using hlim.const_mul C)
  · unfold mean
    exact div_nonneg (integral_nonneg hf) (hr n).le
  · unfold mean
    have hint_le : (∫ x in R n, f x ∂μ) ≤ ∫ x in B n, f x ∂μ :=
      setIntegral_mono_set (hfi n) (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall (hsub n))
    have hint_nn : 0 ≤ ∫ x in B n, f x ∂μ := integral_nonneg hf
    have hdiv : (∫ x in R n, f x ∂μ) / (μ (R n)).toReal ≤
        C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) := by
      rw [div_le_iff₀ (hr n)]
      have h1 : (∫ x in R n, f x ∂μ) * (μ (B n)).toReal ≤
          (∫ x in B n, f x ∂μ) * (C * (μ (R n)).toReal) := by
        calc (∫ x in R n, f x ∂μ) * (μ (B n)).toReal
            ≤ (∫ x in B n, f x ∂μ) * (μ (B n)).toReal :=
              mul_le_mul_of_nonneg_right hint_le (hb n).le
          _ ≤ (∫ x in B n, f x ∂μ) * (C * (μ (R n)).toReal) :=
              mul_le_mul_of_nonneg_left (hvol n) hint_nn
      have hne : (μ (B n)).toReal ≠ 0 := (hb n).ne'
      calc (∫ x in R n, f x ∂μ)
          = ((∫ x in R n, f x ∂μ) * (μ (B n)).toReal) / (μ (B n)).toReal := by
              field_simp [hne]
        _ ≤ ((∫ x in B n, f x ∂μ) * (C * (μ (R n)).toReal)) / (μ (B n)).toReal :=
              div_le_div_of_nonneg_right h1 (hb n).le
        _ = C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) * (μ (R n)).toReal := by
              ring
    exact hdiv
