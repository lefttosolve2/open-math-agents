import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.H2: hypothesis H2 of reduction DensityHypothesis.guth_maynard_zero_density.R1.H2.R3
-- Credit: @DmitriyBereza
-- H2 := ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 1 → zetaZeroCount σ 2 ≤ zetaZeroCount (4 / 5) 2

open DensityHypothesis

private lemma finite_zero_support {S : Set ℂ} {σ T : ℝ}
    (hS : S ⊆ {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
  (zetaZeroSet_finite σ T).subset fun z hz => by
    have hh := hS hz.1
    have hzero : riemannZeta z = 0 := by
      by_contra hn
      exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, hzero⟩

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H2 := by
  intro σ hσ _
  let A := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2}
  let B := {z : ℂ | 4 / 5 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2}
  have hAB : A ⊆ B := fun z hz => ⟨hσ.trans hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
  have hB := finite_zero_support (σ := 4 / 5) (T := 2) (S := B) Set.Subset.rfl
  have hA := finite_zero_support hAB
  change Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ hA, finsum_mem_eq_sum _ hB]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨hAB hz.1, hz.2⟩
