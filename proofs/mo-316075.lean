import OMAStatements.S_mo_316075
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  unfold OMA.S_mo_316075.mean at *
  have hnonneg : ∀ n, 0 ≤ ∫ x in B n, f x ∂μ := by
    intro n
    exact integral_nonneg (fun x => hf x)
  have hbound : ∀ n, (∫ x in R n, f x ∂μ) ≤ ∫ x in B n, f x ∂μ := by
    intro n
    apply setIntegral_mono_set (hfi n)
    · exact ae_of_all _ (fun x => hf x)
    · exact Filter.Eventually.of_forall (fun x hx => hsub n hx)
  have hratio : ∀ n, (∫ x in R n, f x ∂μ) / (μ (R n)).toReal ≤
      C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) := by
    intro n
    have hb0 : 0 ≤ ∫ x in B n, f x ∂μ := hnonneg n
    have hfirst : (∫ x in R n, f x ∂μ) / (μ (R n)).toReal ≤
        (∫ x in B n, f x ∂μ) / (μ (R n)).toReal := by
      exact div_le_div_of_nonneg_right (hbound n) (le_of_lt (hr n))
    have hbc : (μ (B n)).toReal / C ≤ (μ (R n)).toReal := by
      apply (div_le_iff₀ hC).2
      simpa [mul_comm] using hvol n
    have hsecond : (∫ x in B n, f x ∂μ) / (μ (R n)).toReal ≤
        C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) := by
      calc
        (∫ x in B n, f x ∂μ) / (μ (R n)).toReal ≤
            (∫ x in B n, f x ∂μ) / ((μ (B n)).toReal / C) := by
              exact div_le_div_of_nonneg_left hb0 (div_pos (hb n) hC) hbc
        _ = C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) := by
          field_simp
    exact hfirst.trans hsecond
  have hzero : Tendsto (fun n => C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds.mul hlim)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n =>
    div_nonneg (integral_nonneg (fun x => hf x)) (le_of_lt (hr n))))
    (Filter.Eventually.of_forall (fun n => hratio n)) hzero
