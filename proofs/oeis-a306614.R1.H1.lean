import OMAReductions.R_oeis_a306614_R1
import Mathlib

-- READY step oeis-a306614.R1.H1 | PR 124942 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a306614

set_option maxHeartbeats 8000000 in
theorem H1 : OMA.R_oeis_a306614_R1.H1 := by
  intro n hn h0 h8
  interval_cases n
  · exact ⟨(1), (0), (0), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-1), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-1), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (0), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (0), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-1), (-1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(1), (0), (1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-1), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-1), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (1), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (1), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (0), (1), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (-1), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (2), (1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (2), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (1), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(4), (0), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (2), (-1), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (-2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (0), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (1), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (0), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-1), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(1), (3), (0), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (0), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-1), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (3), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (2), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (0), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (1), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (3), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (3), (-2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (0), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (3), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (3), (-2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(6), (3), (-1), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (3), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (1), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (2), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (3), (-2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (2), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (3), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(4), (3), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (0), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (-1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (3), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (2), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(4), (0), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (2), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (2), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (2), (-1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (0), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (-1), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (2), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(1), (4), (0), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (-1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (-1), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (4), (0), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (1), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (0), (-2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (-2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (4), (1), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-1), (-2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (3), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (0), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (0), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (0), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (4), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(4), (0), (0), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (2), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (0), (2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (0), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (1), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-2), (-2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(1), (0), (-3), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-3), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (1), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (1), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-1), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (2), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (2), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (3), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (2), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (2), (-2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(4), (0), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (3), (2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (2), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (1), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(4), (3), (1), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (2), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (0), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-3), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(1), (3), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (1), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (3), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (4), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (3), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (3), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (4), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (2), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (3), (-3), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (4), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (3), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(9), (3), (-1), (-2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(4), (4), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(6), (3), (2), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(7), (1), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(5), (2), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (3), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(5), (4), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(5), (3), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (3), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(7), (2), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(8), (0), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(8), (1), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(5), (3), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (3), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(6), (4), (0), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(6), (3), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(7), (0), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(6), (3), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(6), (4), (1), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (0), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (-1), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (4), (0), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-3), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-3), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(7), (2), (2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (-3), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (3), (-1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (0), (3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (5), (1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (5), (1), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (3), (-1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(4), (0), (-3), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (2), (3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (0), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (-3), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (1), (3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(1), (4), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (4), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (5), (-2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (4), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (4), (-3), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (4), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (5), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (4), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (5), (-2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (5), (-2), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (5), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(6), (0), (-3), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (-3), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (5), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(2), (3), (-3), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (0), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (1), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (5), (-2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (0), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (1), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (3), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(5), (4), (-3), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (3), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (2), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(11), (2), (-2), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (3), (-3), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (2), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (5), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(4), (0), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (5), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (2), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1), (5), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(8), (4), (0), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (3), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(2), (5), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(6), (4), (-3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (2), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(5), (1), (-3), (2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(3), (5), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(7), (4), (-3), (0), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (5), (2), (-1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(5), (3), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨(6), (3), (-3), (-2), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(8), (0), (3), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(4), (5), (2), (1), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(11), (2), (2), (2), by norm_num, by norm_num, by norm_num⟩

end LB5a306614

theorem OMA.solution : OMA.R_oeis_a306614_R1.H1 := LB5a306614.H1
