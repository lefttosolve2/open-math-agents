import OMAReductions.R_oeis_a075409_R1
import Mathlib

/-! Proof of step `oeis-a075409.R1.H1`. -/

-- Step oeis-a075409.R1.H1: explicit factorial-centered prime witnesses
-- Credit: @wqty123

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a075409_R1.H1 := by
  intro n hn hnle
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
