import OMAReductions.R_oeis_a123371_R1
import Mathlib.Tactic
-- Step oeis-a123371.R1.H1: hypothesis H1 of reduction oeis-a123371.R1
-- Credit: @ehsanmok
-- Explicit k for each 1 <= n <= 4: 1 + (1 + 2 + 3) = 7, 1 + (1 + 8 + 27) = 37, 1 + (1 + 32 + 243) = 277 and
-- 1 + (1 + 128 + 2187 + 16384) = 18701, all prime (sums by decide, primality by norm_num).

theorem OMA.solution : OMA.R_oeis_a123371_R1.H1 := by
  intro n h1 h4
  interval_cases n
  · exact ⟨3, by norm_num, by rw [show 1 + ∑ i ∈ Finset.Icc 1 3, i ^ (2 * 1 - 1) = 7 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show 1 + ∑ i ∈ Finset.Icc 1 3, i ^ (2 * 2 - 1) = 37 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show 1 + ∑ i ∈ Finset.Icc 1 3, i ^ (2 * 3 - 1) = 277 by decide]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [show 1 + ∑ i ∈ Finset.Icc 1 4, i ^ (2 * 4 - 1) = 18701 by decide]; norm_num⟩
