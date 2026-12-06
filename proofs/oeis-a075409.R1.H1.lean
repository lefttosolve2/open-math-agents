import OMAReductions.R_oeis_a075409_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a075409_R1.H1 := by
  intro n h2 h8
  interval_cases n
  · exact ⟨0, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨1, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨5, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨7, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨19, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨19, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨31, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
