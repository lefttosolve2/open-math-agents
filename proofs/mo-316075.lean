import OMAStatements.S_mo_316075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have hlim' : Filter.Tendsto (fun n => C * OMA.S_mo_316075.mean μ f (B n))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hlim.const_mul C
  have hRnn : ∀ n, 0 ≤ ∫ x in R n, f x ∂μ := fun n =>
    MeasureTheory.integral_nonneg (fun x => hf x)
  have hBnn : ∀ n, 0 ≤ ∫ x in B n, f x ∂μ := fun n =>
    MeasureTheory.integral_nonneg (fun x => hf x)
  have hmono : ∀ n, ∫ x in R n, f x ∂μ ≤ ∫ x in B n, f x ∂μ := fun n =>
    MeasureTheory.setIntegral_mono_set (hfi n) (Filter.Eventually.of_forall hf)
      (HasSubset.Subset.eventuallyLE (hsub n))
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim'
  · unfold OMA.S_mo_316075.mean
    exact div_nonneg (hRnn n) (hr n).le
  · unfold OMA.S_mo_316075.mean
    rw [div_le_iff₀ (hr n)]
    have h1 : (∫ x in B n, f x ∂μ) / (μ (B n)).toReal * (μ (B n)).toReal
        = ∫ x in B n, f x ∂μ :=
      div_mul_cancel₀ _ (hb n).ne'
    have h2 : (∫ x in B n, f x ∂μ) / (μ (B n)).toReal * (μ (B n)).toReal ≤
        (∫ x in B n, f x ∂μ) / (μ (B n)).toReal * (C * (μ (R n)).toReal) :=
      mul_le_mul_of_nonneg_left (hvol n) (div_nonneg (hBnn n) (hb n).le)
    calc ∫ x in R n, f x ∂μ ≤ ∫ x in B n, f x ∂μ := hmono n
      _ = (∫ x in B n, f x ∂μ) / (μ (B n)).toReal * (μ (B n)).toReal := h1.symm
      _ ≤ (∫ x in B n, f x ∂μ) / (μ (B n)).toReal * (C * (μ (R n)).toReal) := h2
      _ = C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) * (μ (R n)).toReal := by ring
