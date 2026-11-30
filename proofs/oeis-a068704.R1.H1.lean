import OMAReductions.R_oeis_a068704_R1
import Mathlib.Tactic
-- Step oeis-a068704.R1.H1: hypothesis H1 of reduction oeis-a068704.R1
-- Credit: @ehsanmok
-- Explicit k for each 1 <= n <= 10: powerConcat n k = 11, 421, 31, 41, 2551, 61, 71, 6481, 8191, 101, all prime.

open OMA.S_oeis_a068704

theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n h1 h10
  interval_cases n
  · exact ⟨1, by norm_num, by rw [show powerConcat 1 1 = 11 by norm_num [powerConcat, concat10]]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show powerConcat 2 2 = 421 by norm_num [powerConcat, concat10]]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show powerConcat 3 1 = 31 by norm_num [powerConcat, concat10]]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show powerConcat 4 1 = 41 by norm_num [powerConcat, concat10]]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show powerConcat 5 2 = 2551 by norm_num [powerConcat, concat10]]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show powerConcat 6 1 = 61 by norm_num [powerConcat, concat10]]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show powerConcat 7 1 = 71 by norm_num [powerConcat, concat10]]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show powerConcat 8 2 = 6481 by norm_num [powerConcat, concat10]]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [show powerConcat 9 2 = 8191 by norm_num [powerConcat, concat10]]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show powerConcat 10 1 = 101 by norm_num [powerConcat, concat10]]; norm_num⟩
