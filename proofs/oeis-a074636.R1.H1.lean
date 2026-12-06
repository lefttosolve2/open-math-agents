import OMAReductions.R_oeis_a074636_R1
import Mathlib

open OMA.S_oeis_a074636


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a074636_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · exact ⟨2, by norm_num, by decide +kernel⟩
  · exact ⟨5, by norm_num, by decide +kernel⟩
  · exact ⟨5, by norm_num, by decide +kernel⟩
  · exact ⟨100, by norm_num, by decide +kernel⟩
  · exact ⟨17, by norm_num, by decide +kernel⟩
  · exact ⟨12, by norm_num, by decide +kernel⟩
  · exact ⟨100, by norm_num, by decide +kernel⟩
  · exact ⟨204, by norm_num, by decide +kernel⟩
  · exact ⟨171, by norm_num, by decide +kernel⟩
  · exact ⟨34, by norm_num, by decide +kernel⟩
  · exact ⟨46, by norm_num, by decide +kernel⟩
  · exact ⟨19, by norm_num, by decide +kernel⟩
  · exact ⟨204, by norm_num, by decide +kernel⟩
  · exact ⟨176, by norm_num, by decide +kernel⟩
  · exact ⟨80, by norm_num, by decide +kernel⟩
  · exact ⟨80, by norm_num, by decide +kernel⟩
  · exact ⟨286, by norm_num, by decide +kernel⟩
  · exact ⟨28, by norm_num, by decide +kernel⟩
  · exact ⟨30, by norm_num, by decide +kernel⟩
  · exact ⟨286, by norm_num, by decide +kernel⟩
  · exact ⟨46, by norm_num, by decide +kernel⟩
  · exact ⟨100, by norm_num, by decide +kernel⟩
  · exact ⟨204, by norm_num, by decide +kernel⟩
  · exact ⟨80, by norm_num, by decide +kernel⟩
  · exact ⟨100, by norm_num, by decide +kernel⟩
  · exact ⟨80, by norm_num, by decide +kernel⟩
  · exact ⟨100, by norm_num, by decide +kernel⟩
  · exact ⟨49, by norm_num, by decide +kernel⟩
  · exact ⟨323, by norm_num, by decide +kernel⟩
  · exact ⟨171, by norm_num, by decide +kernel⟩
  · exact ⟨101, by norm_num, by decide +kernel⟩
  · exact ⟨286, by norm_num, by decide +kernel⟩
  · exact ⟨51, by norm_num, by decide +kernel⟩
  · exact ⟨2546, by norm_num, by decide +kernel⟩
  · exact ⟨171, by norm_num, by decide +kernel⟩
  · exact ⟨100, by norm_num, by decide +kernel⟩
  · exact ⟨171, by norm_num, by decide +kernel⟩
  · exact ⟨904, by norm_num, by decide +kernel⟩
  · exact ⟨176, by norm_num, by decide +kernel⟩
  · exact ⟨904, by norm_num, by decide +kernel⟩
