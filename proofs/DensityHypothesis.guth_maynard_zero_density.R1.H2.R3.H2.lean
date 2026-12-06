import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.H2: hypothesis H2 of reduction DensityHypothesis.guth_maynard_zero_density.R1.H2.R3
-- Credit: @para1lel
-- H2 := ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 1 → zetaZeroCount σ 2 ≤ zetaZeroCount (4 / 5) 2

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H2 := by
  intro σ hσ _
  let box (a : ℝ) := {z : ℂ | a ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2}
  have inc : box σ ⊆ box (4 / 5) := fun _ hz => ⟨hσ.trans hz.1, hz.2⟩
  have finiteSupport (a : ℝ) :
      (box a ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    (DensityHypothesis.zetaZeroSet_finite a 2).subset fun z hz => by
      refine ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2, ?_⟩
      by_contra hn
      exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
  change Complex.zeroCountOn riemannZeta (box σ) ≤ Complex.zeroCountOn riemannZeta (box (4 / 5))
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ (finiteSupport σ), finsum_mem_eq_sum _ (finiteSupport (4 / 5))]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨inc hz.1, hz.2⟩

