import OMAReductions.R_oeis_a084746_R1
import Mathlib.Tactic
-- Step oeis-a084746.R1.H1: hypothesis H1 of reduction oeis-a084746.R1
-- Credit: @ehsanmok
-- Explicit k for each 2 <= n <= 10: 2^2-2 = 2, 3-1 = 2, 4-1 = 3, 5^2-2 = 23, 6-1 = 5, 7^2-2 = 47, 8-1 = 7,
-- 9^2-2 = 79, 10^3-3 = 997, all prime by norm_num.

theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  intro n h2 h10
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
