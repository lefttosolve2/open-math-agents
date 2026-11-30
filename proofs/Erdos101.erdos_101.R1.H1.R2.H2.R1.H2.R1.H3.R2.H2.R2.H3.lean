import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R1.H3.R2.H2.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R1.H3.R2.H2.R2
-- Credit: @Greenwoodyy
-- Light vertices (degree < 2δn) carry at most |S|·2δn ≤ 2δn² of the 4|A| ≥ 4δn² incidences,
-- so the heavy ones carry at least 2δn²; each has degree ≤ |S| ≤ n, so there are at least 2δn of them.

open Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R2.H3 := by
  intro δ hδ n S A hSn hsum hcap hA
  classical
  set d : _ → ℝ := fun p => ((A.filter (fun L => p ∈ L)).card : ℝ) with hd
  show 2 * δ * (n : ℝ) ≤ ((S.filter (fun p => 2 * δ * (n : ℝ) ≤ d p)).card : ℝ) ∧
    2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ S.filter (fun p => 2 * δ * (n : ℝ) ≤ d p), d p
  set H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ d p) with hH
  have hn : (S.card : ℝ) ≤ n := by exact_mod_cast hSn
  have htot : ∑ p ∈ S, d p = 4 * (A.card : ℝ) := by
    simp only [hd]; exact_mod_cast hsum
  have hsplit : ∑ p ∈ S, d p = ∑ p ∈ H, d p + ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p), d p :=
    (sum_filter_add_sum_filter_not S _ d).symm
  have hlight : ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p), d p ≤
      ((S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p)).card : ℝ) * (2 * δ * n) := by
    have := sum_le_card_nsmul (S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p)) d (2 * δ * n)
      (fun p hp => le_of_lt (not_le.mp (mem_filter.mp hp).2))
    simpa [nsmul_eq_mul] using this
  have hcardl : ((S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p)).card : ℝ) ≤ n :=
    le_trans (by exact_mod_cast card_filter_le _ _) hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hheavy : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, d p := by
    have h1 : ((S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p)).card : ℝ) * (2 * δ * n) ≤
        n * (2 * δ * n) := mul_le_mul_of_nonneg_right hcardl (by positivity)
    nlinarith
  refine ⟨?_, hheavy⟩
  have hHle : ∑ p ∈ H, d p ≤ (H.card : ℝ) * n := by
    have := sum_le_card_nsmul H d n (fun p hp => by
      simp only [hd]
      exact le_trans (by exact_mod_cast hcap p (mem_filter.mp hp).1) hn)
    simpa [nsmul_eq_mul] using this
  rcases eq_or_lt_of_le hn0 with h0 | hpos
  · rw [← h0]; simp
  · have : 2 * δ * (n : ℝ) * n ≤ (H.card : ℝ) * n := by nlinarith
    exact le_of_mul_le_mul_right this hpos
