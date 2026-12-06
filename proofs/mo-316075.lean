import OMAStatements.S_mo_316075

open OMA.S_mo_316075 MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C hC hf hfi hsub hr hb hvol hlim
  have hpos (S : Set X) : 0 ≤ mean μ f S :=
    div_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall hf)) ENNReal.toReal_nonneg
  have hdivide (n : ℕ) : mean μ f (R n) ≤ C*mean μ f (B n) := by
    unfold mean
    apply (div_le_iff₀ (hr n)).2
    calc
      _ ≤ (∫ x in B n, f x ∂μ) :=
        setIntegral_mono_set (hfi n) (Eventually.of_forall hf) (Eventually.of_forall (hsub n))
      _ = (∫ x in B n, f x ∂μ)/(μ (B n)).toReal * (μ (B n)).toReal := by
        exact (div_mul_cancel₀ _ (hb n).ne').symm
      _ ≤ (∫ x in B n, f x ∂μ)/(μ (B n)).toReal * (C*(μ (R n)).toReal) :=
        mul_le_mul_of_nonneg_left (hvol n) (hpos (B n))
      _ = _ := by ring
  have ht : Tendsto (fun n => C*mean μ f (B n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hlim
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  refine ⟨N,fun n hn => ?_⟩
  have hd := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hC.le (hpos (B n)))] at hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hpos (R n))]
  exact (hdivide n).trans_lt hd