import OMAStatements.S_mo_316075

namespace OMA.P_mo_316075

open OMA.S_mo_316075 MeasureTheory Filter Topology

theorem solution : ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (R B : ℕ → Set X) (C : ℝ) (hC : 0 < C) (hf : ∀ x, 0 ≤ f x) (hfi : ∀ n, IntegrableOn f (B n) μ) (hsub : ∀ n, R n ⊆ B n) (hr : ∀ n, 0 < (μ (R n)).toReal) (hb : ∀ n, 0 < (μ (B n)).toReal) (hvol : ∀ n, (μ (B n)).toReal ≤ C*(μ (R n)).toReal) (hlim : Tendsto (fun n => mean μ f (B n)) atTop (𝓝 0)),
    Tendsto (fun n => mean μ f (R n)) atTop (𝓝 0) := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have hnn : ∀ n, 0 ≤ mean μ f (R n) := fun n =>
    div_nonneg (integral_nonneg fun x => hf x) (le_of_lt (hr n))
  have hle : ∀ n, mean μ f (R n) ≤ C * mean μ f (B n) := fun n => by
    unfold mean
    have hint : ∫ x in R n, f x ∂μ ≤ ∫ x in B n, f x ∂μ :=
      setIntegral_mono_set (hfi n) (Filter.Eventually.of_forall fun x => hf x)
        (Filter.Eventually.of_forall fun x hx => hsub n hx)
    have hint_nn : 0 ≤ ∫ x in B n, f x ∂μ := integral_nonneg fun x => hf x
    rw [mul_div_assoc', div_le_div_iff₀ (hr n) (hb n)]
    calc (∫ x in R n, f x ∂μ) * (μ (B n)).toReal
        ≤ (∫ x in B n, f x ∂μ) * (μ (B n)).toReal :=
          mul_le_mul_of_nonneg_right hint (le_of_lt (hb n))
      _ ≤ (∫ x in B n, f x ∂μ) * (C * (μ (R n)).toReal) :=
          mul_le_mul_of_nonneg_left (hvol n) hint_nn
      _ = C * (∫ x in B n, f x ∂μ) * (μ (R n)).toReal := by ring
  refine squeeze_zero hnn hle ?_
  simpa using hlim.const_mul C

end OMA.P_mo_316075

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := OMA.P_mo_316075.solution
