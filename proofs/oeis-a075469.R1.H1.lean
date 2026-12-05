import OMAReductions.R_oeis_a075469_R1
import Mathlib

-- Step oeis-a075469.R1.H1: explicit witnesses m = 1, 4, 15, 42, 7 for n = 2..6; primality by norm_num.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a075469_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
