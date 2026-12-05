import OMAReductions.R_oeis_a075409_R1
import Mathlib

-- Step oeis-a075409.R1.H1: explicit witnesses m = 0, 1, 5, 7, 19, 19, 31 for n = 2..8; primality by norm_num.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a075409_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨1, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨5, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨7, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨19, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨19, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨31, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
