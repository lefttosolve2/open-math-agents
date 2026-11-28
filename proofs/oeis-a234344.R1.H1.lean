import OMAReductions.R_oeis_a234344_R1
import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a234344_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨3, 1, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 2, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 1, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 2, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 2, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 2, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 2, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 3, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 2, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 3, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 3, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 3, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 3, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 3, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 3, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 4, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 3, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨24, 4, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 3, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 4, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 3, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨24, 4, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 5, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨30, 4, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨30, 4, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 4, 4, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨30, 4, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨30, 4, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨20, 4, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨30, 4, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 5, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨36, 6, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨24, 4, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨34, 8, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨30, 4, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨42, 6, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨42, 6, 1, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨42, 6, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨30, 4, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨40, 8, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨42, 6, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨40, 8, 5, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨42, 6, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨42, 6, 5, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨42, 6, 2, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨48, 8, 3, by decide, by decide, by decide, by decide, by norm_num⟩