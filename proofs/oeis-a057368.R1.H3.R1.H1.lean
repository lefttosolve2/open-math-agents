import OMAReductions.R_oeis_a057368_R1_H3_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1.H1 := by
  intro n hp h4 h5
  have h2 := hp.two_le
  interval_cases n
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨38, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨58, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨38, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨58, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
