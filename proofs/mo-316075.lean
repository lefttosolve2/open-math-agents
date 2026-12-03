import OMAStatements.S_mo_316075
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have h0 : ∀ n, 0 ≤ OMA.S_mo_316075.mean μ f (R n) := fun n =>
    div_nonneg (MeasureTheory.integral_nonneg hf) ENNReal.toReal_nonneg
  have h1 : ∀ n, OMA.S_mo_316075.mean μ f (R n) ≤ C * OMA.S_mo_316075.mean μ f (B n) := by
    intro n
    unfold OMA.S_mo_316075.mean
    have hI : (∫ x in R n, f x ∂μ) ≤ ∫ x in B n, f x ∂μ :=
      MeasureTheory.setIntegral_mono_set (hfi n) (Filter.Eventually.of_forall hf)
        (LE.le.eventuallyLE (hsub n))
    have hIB : 0 ≤ ∫ x in B n, f x ∂μ := MeasureTheory.integral_nonneg hf
    calc (∫ x in R n, f x ∂μ) / (μ (R n)).toReal
        ≤ (∫ x in B n, f x ∂μ) / (μ (R n)).toReal :=
          (div_le_div_iff₀ (hr n) (hr n)).mpr (mul_le_mul_of_nonneg_right hI (hr n).le)
      _ ≤ C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (hr n) (hb n)]
          nlinarith [hvol n, hIB, mul_le_mul_of_nonneg_left (hvol n) hIB]
  have hlim' : Filter.Tendsto (fun n => C * OMA.S_mo_316075.mean μ f (B n)) Filter.atTop
      (nhds 0) := by
    simpa using hlim.const_mul C
  exact squeeze_zero h0 h1 hlim'
