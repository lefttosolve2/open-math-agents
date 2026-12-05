import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1

-- Step Arxiv.2501.03234.conjecture_4_2.R1.H2.R1.H2: hypothesis H2 of reduction Arxiv.2501.03234.conjecture_4_2.R1.H2.R1
-- Credit: @survexman
-- H2 := ∀ n : ℕ, 3 * 2 ^ 10 ≤ n → (4 : ℚ) < ∑ k ∈ Finset.range n, (1 : ℚ) / (2 * (k : ℚ) + 1)
-- The bound is the proved lemma `odd_harmonic_gt_four` of the merged parent reduction
-- Arxiv.2501.03234.conjecture_4_2.R1 (odd harmonic doubling from 3 * 2 ^ 10 terms plus monotonicity).

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1.H2 := by
  intro n hn
  exact OMA.R_Arxiv_2501_03234_conjecture_4_2_R1.odd_harmonic_gt_four n hn
