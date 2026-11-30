import OMAReductions.R_oeis_a214498_R1
import Mathlib

-- READY step oeis-a214498.R1.H1 | PR 124889 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a214498

set_option maxHeartbeats 8000000 in
theorem H1 : OMA.R_oeis_a214498_R1.H1 := by
  intro n hn h0
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact ⟨78, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨141, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩

end LB5a214498

theorem OMA.solution : OMA.R_oeis_a214498_R1.H1 := LB5a214498.H1
