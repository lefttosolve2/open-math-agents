import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.H2`

For any `σ` with `4 / 5 ≤ σ ≤ 1`, the zero-counting rectangle
`{z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2}` is contained in the wider rectangle for
`4 / 5`. Since the zeta zero set in each rectangle is finite, the support of
`analyticOrderNatAt riemannZeta` on each rectangle is finite, and monotonicity of finite sums over
nonnegative natural numbers yields `zetaZeroCount σ 2 ≤ zetaZeroCount (4 / 5) 2`.
-/

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H2 := by
  intro σ hσ _
  let A : Set ℂ := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2}
  let B : Set ℂ := {z : ℂ | 4 / 5 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2}
  have hAB : A ⊆ B := fun z hz => ⟨hσ.trans hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
  have hB : (B ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    (DensityHypothesis.zetaZeroSet_finite (4 / 5) 2).subset fun z hz => by
      have hzero : riemannZeta z = 0 := by
        by_contra hn
        exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
      exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2, hzero⟩
  have hA : (A ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    hB.subset fun z hz => ⟨hAB hz.1, hz.2⟩
  change Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ hA, finsum_mem_eq_sum _ hB]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨hAB hz.1, hz.2⟩
