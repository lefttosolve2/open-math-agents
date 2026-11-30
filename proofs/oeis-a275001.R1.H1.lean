import OMAReductions.R_oeis_a275001_R1
-- Step oeis-a275001.R1.H1: hypothesis H1 of reduction oeis-a275001.R1
-- Credit: @muhuuh

/-!
A finite check: every `23 < n ≤ 300` is an explicit sum of at most eight squares of primes
(by `norm_num` and `fin_cases`).
-/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a275001_R1.H1 := by
  intro n hn h23
  interval_cases n
  · exact ⟨6, by norm_num, ![2, 2, 2, 2, 2, 2], (by decide), by decide⟩
  · exact ⟨1, by norm_num, ![5], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 3, 3], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 3, 3], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 2, 2, 2, 2, 2, 2], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![2, 5], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 3, 3], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 3, 3], (by decide), by decide⟩
  · exact ⟨8, by norm_num, ![2, 2, 2, 2, 2, 2, 2, 2], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 2, 5], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![3, 5], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 3, 3, 3], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 3, 3], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 2, 5], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 3, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 3, 3, 3], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 3, 3], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 2, 5], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 3, 5], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 3, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 3, 3, 3, 3], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 3, 3], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 3, 5], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 3, 5], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 2, 2, 3, 3, 3, 3], (by decide), by decide⟩
  · exact ⟨1, by norm_num, ![7], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![5, 5], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 3, 3, 5], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 3, 5], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![2, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 5, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 3, 3, 5], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 3, 5], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 2, 7], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![3, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 5, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 3, 3, 3, 5], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 2, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 3, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 5, 5], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 2, 2, 3, 3, 3, 5], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 2, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 3, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 3, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 5, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 2, 2, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 3, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 3, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 5, 5], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 2, 2, 2, 2, 2, 7], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![5, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![5, 5, 5], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 3, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 5, 5], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 5, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 3, 7], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 3, 5, 5], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 5, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 5, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 3, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 5, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 5, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 3, 3, 7], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 2, 5, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 3, 5, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 5, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 3, 3, 3, 7], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 3, 5, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 5, 7], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![7, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![5, 5, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 5, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 7, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 5, 5, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 5, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 3, 5, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 7, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 7, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 5, 5, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 5, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 7, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 5, 5, 7], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 5, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 2, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 3, 7, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 5, 5, 7], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 5, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 3, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 7, 7], (by decide), by decide⟩
  · exact ⟨1, by norm_num, ![11], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 3, 3, 5, 5, 5, 5], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![5, 7, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 5, 7], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![2, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 3, 5, 5, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 5, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 5, 5, 5, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 2, 11], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![3, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 5, 7, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 5, 7, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 2, 11], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 3, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 5, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 5, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 2, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 3, 11], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 3, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 3, 5, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 5, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 3, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 3, 11], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 2, 2, 3, 5, 7, 7], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 5, 7, 7], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![5, 11], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![7, 7, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 3, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![5, 5, 5, 5, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 5, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 7, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 3, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 5, 5, 5, 5, 7], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 5, 11], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 5, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 7, 7, 7], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 3, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 5, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 5, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 7, 7, 7], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 3, 3, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 2, 5, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 3, 5, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 5, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 7, 7, 7], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 3, 3, 3, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 3, 5, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 5, 11], (by decide), by decide⟩
  · exact ⟨1, by norm_num, ![13], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![7, 11], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![5, 5, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![5, 7, 7, 7], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![2, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 7, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 5, 5, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 5, 7, 7, 7], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 2, 13], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![3, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 7, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 5, 5, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 2, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 3, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 7, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 5, 5, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 2, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 3, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 3, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 7, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 5, 5, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 3, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 3, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 7, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 5, 5, 11], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![5, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![5, 7, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 3, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 7, 11], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 5, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 3, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 3, 7, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 5, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 5, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 3, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 5, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 5, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 3, 3, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 2, 5, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 3, 5, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 5, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 3, 3, 3, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 3, 5, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 5, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![7, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![5, 5, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 5, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 7, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 5, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 3, 5, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 7, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 7, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 5, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 7, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 7, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 5, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 2, 7, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 3, 7, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 7, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 5, 5, 7, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 3, 7, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 7, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![11, 11], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![5, 7, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 7, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 11, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 5, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 3, 7, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 2, 11, 11], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 11, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 5, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 2, 11, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 5, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 2, 11, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 5, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 3, 3, 5, 5, 5, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![5, 11, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 3, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 5, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 3, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 3, 3, 3, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 2, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 5, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 3, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 2, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 3, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 3, 5, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 3, 3, 3, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 2, 2, 2, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![2, 2, 3, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![3, 3, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨6, by norm_num, ![3, 3, 5, 5, 7, 13], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![3, 3, 3, 3, 3, 11, 11], (by decide), by decide⟩
  · exact ⟨7, by norm_num, ![2, 2, 2, 3, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨1, by norm_num, ![17], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![11, 13], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![7, 11, 11], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![5, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![2, 17], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 11, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![2, 7, 11, 11], (by decide), by decide⟩
  · exact ⟨5, by norm_num, ![2, 5, 5, 11, 11], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![2, 2, 17], (by decide), by decide⟩
  · exact ⟨2, by norm_num, ![3, 17], (by decide), by decide⟩
  · exact ⟨3, by norm_num, ![3, 11, 13], (by decide), by decide⟩
  · exact ⟨4, by norm_num, ![3, 7, 11, 11], (by decide), by decide⟩
