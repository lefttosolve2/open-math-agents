import OMAReductions.R_oeis_a275001_R1
import Mathlib

-- READY step oeis-a275001.R1.H1 | PR 125004 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a275001

set_option maxHeartbeats 8000000 in
theorem H1 : OMA.R_oeis_a275001_R1.H1 := by
  intro n hn h23
  interval_cases n
  · exact ⟨6, by norm_num, ![2, 2, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨1, by norm_num, ![5], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![3, 3, 3], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![2, 2, 2, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![5, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨8, by norm_num, ![2, 2, 2, 2, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![5, 2, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![5, 2, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![5, 3, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 3, 3, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![3, 3, 3, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨1, by norm_num, ![7], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![5, 5], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 3, 3, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![5, 3, 3, 3], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![7, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![5, 5, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![5, 3, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 2, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![7, 3], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![5, 5, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![5, 3, 3, 3, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 2, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 3, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 3, 2], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![5, 3, 3, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 3, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 3, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 2, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 3, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![7, 2, 2, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![7, 5], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![5, 5, 5], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 3, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 5, 3, 3, 3], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 5, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 5, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![5, 5, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 5, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 5, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 5, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 5, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 5, 5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 3, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 5, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 5, 3, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 5, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 5, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 3, 3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 5, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![5, 5, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![7, 7], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 5, 5], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 5, 5], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 5, 3, 3, 3], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 7, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 5, 5, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 5, 5, 5, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 5, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 7, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 7, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 5, 5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![5, 5, 5, 5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 7, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 7, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 5, 5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![5, 5, 5, 5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 7, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 7, 3, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 7, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 5, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![5, 5, 5, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 7, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 7, 3, 3, 2], by decide, by decide⟩
  · exact ⟨1, by norm_num, ![11], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![5, 5, 5, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 7, 5], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 5, 5, 5], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![11, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 5, 5, 3, 3, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 7, 5, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 5, 5, 5, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 2, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![11, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 7, 5, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 7, 5, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 2, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 7, 5, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 7, 5, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 3, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 7, 5, 3, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 7, 5, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 3, 3, 2], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![7, 7, 5, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 7, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![11, 5], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![7, 7, 7], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 3, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 5, 5, 5, 5], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 5, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 7, 7, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![7, 5, 5, 5, 5, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 5, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 5, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 7, 7, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 5, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 5, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 7, 7, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 3, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 5, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 5, 3, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 5, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 7, 7, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 3, 3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 5, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨1, by norm_num, ![13], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![11, 7], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 5, 5], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![7, 7, 7, 5], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![13, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 7, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 5, 5, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![7, 7, 7, 5, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 2, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![13, 3], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 7, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 5, 5, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 2, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 3, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 7, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 5, 5, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 3, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 3, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 7, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 5, 5, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 3, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 7, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 5, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![13, 5], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 7, 5], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 3, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 7, 3, 3, 3], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 5, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 7, 5, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 7, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 5, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 5, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 7, 5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 5, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 5, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 7, 5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 3, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 5, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 5, 3, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 5, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 7, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 3, 3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 5, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 7, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![13, 7], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 5, 5], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 7, 5, 5], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 5, 3, 3, 3], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 7, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 5, 5, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 7, 5, 5, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 5, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 7, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 7, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 5, 5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 7, 5, 5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 7, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 7, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 5, 5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 7, 5, 5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 7, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 7, 3, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 7, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 5, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 7, 5, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 7, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 7, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 5, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![11, 11], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 7, 5], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 5, 5, 5], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 7, 3, 3, 3], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 11, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 7, 5, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 5, 5, 5, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 7, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 11, 2, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 11, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 7, 5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 5, 5, 5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 11, 2, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 11, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 7, 5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 5, 5, 5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 11, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 11, 3, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 11, 3, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 7, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 5, 5, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 11, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 11, 3, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 7, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![13, 5, 5, 5, 3, 3, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 11, 5], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![13, 7, 5, 5], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 11, 3, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 7, 5, 3, 3, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 11, 5, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 7, 5, 5, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 11, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![13, 7, 5, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 11, 5, 2, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 11, 5, 3], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![13, 7, 5, 5, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 11, 3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 11, 5, 2, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 11, 5, 3, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 7, 5, 5, 3, 2], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![11, 11, 3, 3, 3, 3, 2], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![11, 11, 5, 2, 2, 2, 2], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![11, 11, 5, 3, 2, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 11, 5, 3, 3], by decide, by decide⟩
  · exact ⟨6, by norm_num, ![13, 7, 5, 5, 3, 3], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![11, 11, 3, 3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨7, by norm_num, ![11, 11, 5, 3, 2, 2, 2], by decide, by decide⟩
  · exact ⟨1, by norm_num, ![17], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![13, 11], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![11, 11, 7], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 11, 5, 5], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![17, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 11, 2], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 11, 7, 2], by decide, by decide⟩
  · exact ⟨5, by norm_num, ![11, 11, 5, 5, 2], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![17, 2, 2], by decide, by decide⟩
  · exact ⟨2, by norm_num, ![17, 3], by decide, by decide⟩
  · exact ⟨3, by norm_num, ![13, 11, 3], by decide, by decide⟩
  · exact ⟨4, by norm_num, ![11, 11, 7, 3], by decide, by decide⟩

end LB5a275001

theorem OMA.solution : OMA.R_oeis_a275001_R1.H1 := LB5a275001.H1
