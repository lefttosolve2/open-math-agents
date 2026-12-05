import OMAReductions.R_oeis_a123371_R1

-- Step oeis-a123371.R1.H1: hypothesis H1 of reduction oeis-a123371.R1
-- Credit: @58trgrgy2s-oss
-- H1: for n = 1..4 some k > 1 makes 1 + Σ_{i=1}^k i^(2n-1) prime: k = 3, 3, 3, 4 give 7, 37, 277, 18701.

theorem OMA.solution : OMA.R_oeis_a123371_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, by norm_num, by rw [show 1 + ∑ i ∈ Finset.Icc 1 3, i ^ (2 * 1 - 1) = 7 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show 1 + ∑ i ∈ Finset.Icc 1 3, i ^ (2 * 2 - 1) = 37 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show 1 + ∑ i ∈ Finset.Icc 1 3, i ^ (2 * 3 - 1) = 277 by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show 1 + ∑ i ∈ Finset.Icc 1 4, i ^ (2 * 4 - 1) = 18701 by decide]; norm_num⟩
