import OMAReductions.R_oeis_a075469_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a075469_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨4, by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨15, by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨42, by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨7, by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
