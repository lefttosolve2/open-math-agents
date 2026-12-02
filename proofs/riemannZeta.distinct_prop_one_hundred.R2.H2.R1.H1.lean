import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `riemannZeta.distinct_prop_one_hundred.R2.H2.R1.H1`

We prove `3 * N(T, 2T) ≤ 2 * Nd(T, 2T) + ∑ᶠ s ∈ nontrivialZeros riemannZeta T (2 * T), m(s) ^ 2`
for every `T ≥ 0`:
1. The rectangle `{s : ℂ | 0 < s.re ∧ s.re < 1 ∧ T < s.im ∧ s.im ≤ 2 * T}` lies in the closed ball
   of radius `1 + 2 * T` around `0`, so by `Bornology.IsBounded.finite_riemannZeta_zeros`,
   `S := nontrivialZeros riemannZeta T (2 * T)` is finite.
2. Rewriting `N`, `Nd`, and the second-moment `finsum` as finite sums over `hS_fin.toFinset`,
   the bound follows termwise from the sharp quadratic inequality `3 * m ≤ 2 + m ^ 2`
   (which holds for all `m : ℕ`, with equality at `m = 1` and `m = 2`).
-/

private lemma three_mul_le_two_add_sq (m : ℕ) : 3 * m ≤ 2 + m ^ 2 := by
  rcases m with _ | _ | k <;> nlinarith

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R1.H1 := by
  intro T hT
  let B : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ T < s.im ∧ s.im ≤ 2 * T}
  have hB_bdd : Bornology.IsBounded B := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨1 + 2 * T, fun s hs => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |s.re| = s.re := abs_of_pos hs.1
    have him : |s.im| = s.im := abs_of_pos (lt_of_le_of_lt hT hs.2.2.1)
    have hnorm := Complex.norm_le_abs_re_add_abs_im s
    linarith [hs.2.1, hs.2.2.2]
  let S : Set ℂ := ZetaZeros.nontrivialZeros riemannZeta T (2 * T)
  have hS_fin : S.Finite := by
    refine hB_bdd.finite_riemannZeta_zeros.subset fun s hs => ?_
    exact ⟨⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩, hs.1⟩
  have hN : ZetaZeros.N riemannZeta T (2 * T) =
      ∑ s ∈ hS_fin.toFinset, analyticOrderNatAt riemannZeta s := by
    change ∑ᶠ s ∈ S, analyticOrderNatAt riemannZeta s = _
    exact finsum_mem_eq_finite_toFinset_sum _ hS_fin
  have hNd : ZetaZeros.Nd riemannZeta T (2 * T) = hS_fin.toFinset.card := by
    change S.ncard = _
    exact Set.ncard_eq_toFinset_card S hS_fin
  have hM2 : (∑ᶠ s ∈ S, (analyticOrderNatAt riemannZeta s) ^ 2) =
      ∑ s ∈ hS_fin.toFinset, (analyticOrderNatAt riemannZeta s) ^ 2 :=
    finsum_mem_eq_finite_toFinset_sum _ hS_fin
  rw [hN, hNd]
  change 3 * (∑ s ∈ hS_fin.toFinset, analyticOrderNatAt riemannZeta s) ≤
    2 * hS_fin.toFinset.card + ∑ᶠ s ∈ S, (analyticOrderNatAt riemannZeta s) ^ 2
  rw [hM2, Finset.mul_sum]
  have hcard : 2 * hS_fin.toFinset.card = ∑ _s ∈ hS_fin.toFinset, (2 : ℕ) := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcard, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => three_mul_le_two_add_sq (analyticOrderNatAt riemannZeta s)
