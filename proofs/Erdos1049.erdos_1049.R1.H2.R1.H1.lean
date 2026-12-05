import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R1

-- Credit: @GearoidDC
-- Tail estimate for @Alewawa's reduction of Chowla's Lambert series problem.
-- Background: P. Erdős, On arithmetical properties of Lambert series (1948).
-- The estimate below uses only the negative binomial series of order two.

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R1.H1 := by
  intro r hr hr1 N
  let f : ℕ → ℝ := fun n => ((n + 1).divisors.card : ℝ) * r ^ (n + 1)
  let C : ℝ := (N + 1 : ℝ) * r ^ (N + 1)
  have hgeom : HasSum (fun j : ℕ => C * (((j : ℝ) + 1) * r ^ j))
      (C / (1 - r) ^ 2) := by
    have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
    simpa [div_eq_mul_inv] using
      (hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm).mul_left C
  have hpos (j : ℕ) : 0 ≤ f (j + N) := by unfold f; positivity
  have hle (j : ℕ) : f (j + N) ≤ C * (((j : ℝ) + 1) * r ^ j) := by
    have h : ((j + N + 1).divisors.card : ℝ) ≤ (N + 1 : ℝ) * (j + 1 : ℝ) := by
      exact_mod_cast (Nat.card_divisors_le_self (j + N + 1)).trans
        (show j + N + 1 ≤ (N + 1) * (j + 1) by nlinarith)
    unfold f C
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hr.le (j + N + 1))).trans_eq ?_
    rw [show j + N + 1 = N + 1 + j by omega, pow_add]
    ring
  have ht : Summable (fun j => f (j + N)) :=
    Summable.of_nonneg_of_le hpos hle hgeom.summable
  change 0 ≤ (∑' n, f n) - ∑ n ∈ Finset.range N, f n ∧
    (∑' n, f n) - ∑ n ∈ Finset.range N, f n ≤ C / (1 - r) ^ 2
  have hs : Summable f := (summable_nat_add_iff N).mp ht
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  exact ⟨tsum_nonneg hpos, (ht.tsum_le_tsum hle hgeom.summable).trans_eq hgeom.tsum_eq⟩
