import OMAReductions.R_oeis_a075469_R1
import Mathlib

/-! Proof of step `oeis-a075469.R1.H1`. -/

-- Step oeis-a075469.R1.H1: explicit power-centered prime witnesses
-- Credit: @wqty123

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a075469_R1.H1 := by
  intro n hn hnle
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
