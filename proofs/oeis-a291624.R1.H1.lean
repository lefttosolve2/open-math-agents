import OMAReductions.R_oeis_a291624_R1
import Mathlib

-- READY step oeis-a291624.R1.H1 | PR 124371 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a291624

set_option maxHeartbeats 8000000 in
theorem H1 : OMA.R_oeis_a291624_R1.H1 := by
  intro n hn h1 h4
  interval_cases n
  · exact ⟨0, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 0, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 2, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 2, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 4, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 2, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 4, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 6, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 0, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 6, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 2, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 4, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨4, 0, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 7, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 6, 0, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 2, 3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 4, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 6, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 8, 5, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 8, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 0, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 6, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 2, 3, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 0, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 4, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 10, 4, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨4, 2, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 6, 0, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 6, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨7, 8, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 0, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨6, 4, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 2, 3, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 0, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 0, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨4, 0, 3, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 6, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨5, 2, 2, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 0, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 6, 0, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 6, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 10, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 8, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 0, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨6, 4, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 9, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 0, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 0, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 14, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 2, 3, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 14, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 11, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 4, 2, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 14, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 0, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 10, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 0, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨5, 2, 2, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 14, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 6, 0, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 6, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 3, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 14, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 0, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨7, 0, 0, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨6, 4, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 0, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨12, 8, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 14, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨8, 0, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 7, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 16, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 2, 3, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 1, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 4, 2, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 0, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 2, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨4, 0, 3, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 0, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨10, 4, 5, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 14, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 8, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 7, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 6, 0, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 16, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 6, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega

end LB5a291624

theorem OMA.solution : OMA.R_oeis_a291624_R1.H1 := LB5a291624.H1
