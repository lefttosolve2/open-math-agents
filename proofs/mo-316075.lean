import OMAStatements.S_mo_316075

open MeasureTheory Filter Topology OMA.S_mo_316075

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have hscaled : Tendsto (fun n => C * mean μ f (B n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  refine squeeze_zero ?_ ?_ hscaled
  · intro n
    exact div_nonneg (integral_nonneg hf) (hr n).le
  · intro n
    have hIntegral : (∫ x in R n, f x ∂μ) ≤ ∫ x in B n, f x ∂μ :=
      integral_mono_measure (Measure.restrict_mono_set μ (hsub n))
        (Eventually.of_forall hf) (hfi n)
    unfold mean
    rw [← mul_div_assoc, div_le_div_iff₀ (hr n) (hb n)]
    calc
      (∫ x in R n, f x ∂μ) * (μ (B n)).toReal ≤
          (∫ x in B n, f x ∂μ) * (μ (B n)).toReal :=
        mul_le_mul_of_nonneg_right hIntegral (hb n).le
      _ ≤ (∫ x in B n, f x ∂μ) * (C * (μ (R n)).toReal) :=
        mul_le_mul_of_nonneg_left (hvol n) (integral_nonneg hf)
      _ = C * (∫ x in B n, f x ∂μ) * (μ (R n)).toReal := by
        rw [← mul_assoc, mul_comm (∫ x in B n, f x ∂μ) C]
