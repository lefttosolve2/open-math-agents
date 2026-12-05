import OMAStatements.S_mo_316075

/-!
# Proof for MO 316075

Using `0 ≤ f`, `R n ⊆ B n`, and `IntegrableOn f (B n) μ`, monotonicity of the
set integral yields `∫ x in R n, f x ∂μ ≤ ∫ x in B n, f x ∂μ`. Dividing by
`0 < (μ (R n)).toReal` and applying `(μ (B n)).toReal ≤ C * (μ (R n)).toReal`
gives `0 ≤ mean μ f (R n) ≤ C * mean μ f (B n)`, so the squeeze theorem
concludes `mean μ f (R n) → 0`.
-/

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have hnonneg : ∀ n, 0 ≤ OMA.S_mo_316075.mean μ f (R n) := by
    intro n
    unfold OMA.S_mo_316075.mean
    exact div_nonneg (integral_nonneg hf) (hr n).le
  have hle : ∀ n, OMA.S_mo_316075.mean μ f (R n) ≤ C * OMA.S_mo_316075.mean μ f (B n) := by
    intro n
    unfold OMA.S_mo_316075.mean
    have hint : ∫ x in R n, f x ∂μ ≤ ∫ x in B n, f x ∂μ :=
      setIntegral_mono_set (hfi n) (ae_of_all _ hf) (Eventually.of_forall (hsub n))
    have hmul : (∫ x in R n, f x ∂μ) * (μ (B n)).toReal ≤
        (∫ x in B n, f x ∂μ) * (C * (μ (R n)).toReal) := by
      have h1 : (∫ x in R n, f x ∂μ) * (μ (B n)).toReal ≤
          (∫ x in R n, f x ∂μ) * (C * (μ (R n)).toReal) :=
        mul_le_mul_of_nonneg_left (hvol n) (integral_nonneg hf)
      have h2 : (∫ x in R n, f x ∂μ) * (C * (μ (R n)).toReal) ≤
          (∫ x in B n, f x ∂μ) * (C * (μ (R n)).toReal) :=
        mul_le_mul_of_nonneg_right hint (mul_nonneg hC.le (hr n).le)
      exact h1.trans h2
    calc
      (∫ x in R n, f x ∂μ) / (μ (R n)).toReal
          = (∫ x in R n, f x ∂μ) * (μ (B n)).toReal / ((μ (R n)).toReal * (μ (B n)).toReal) := by
        field_simp [(hr n).ne', (hb n).ne']
      _ ≤ (∫ x in B n, f x ∂μ) * (C * (μ (R n)).toReal) /
            ((μ (R n)).toReal * (μ (B n)).toReal) :=
        div_le_div_of_nonneg_right hmul (mul_nonneg (hr n).le (hb n).le)
      _ = C * ((∫ x in B n, f x ∂μ) / (μ (B n)).toReal) := by
        field_simp [(hr n).ne', (hb n).ne']
  have hupper : Tendsto (fun n => C * OMA.S_mo_316075.mean μ f (B n)) atTop (𝓝 0) := by
    simpa using hlim.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hnonneg hle
