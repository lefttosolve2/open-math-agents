import OMAReductions.R_oeis_a035485_R1

-- Step oeis-a035485.R1.H1: hypothesis H1 of reduction oeis-a035485.R1
-- Credit: @joe-salamy-2
-- Witnesses: the least stage n with top n = c, for c = 1..53. Model checked against the
-- OEIS A035485 b-file (b035485.txt) for every n <= 10000.

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a035485_R1.H1 := by
  intro c hc1 hc53
  interval_cases c
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨78, by decide⟩
  · exact ⟨37, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨28, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨349, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨383, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨18, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨29, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨33, by decide⟩
  · exact ⟨210, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨133, by decide⟩
  · exact ⟨32, by decide⟩
  · exact ⟨60, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨106, by decide⟩
  · exact ⟨57, by decide⟩
  · exact ⟨20, by decide⟩
  · exact ⟨48, by decide⟩
  · exact ⟨26, by decide⟩
  · exact ⟨21, by decide⟩
  · exact ⟨35, by decide⟩
  · exact ⟨97, by decide⟩
  · exact ⟨217, by decide⟩
  · exact ⟨25, by decide⟩
  · exact ⟨22, by decide⟩
  · exact ⟨13932, by decide⟩
  · exact ⟨863, by decide⟩
  · exact ⟨205, by decide⟩
  · exact ⟨54, by decide⟩
  · exact ⟨30452, by decide⟩
  · exact ⟨306, by decide⟩
  · exact ⟨2591, by decide⟩
  · exact ⟨40, by decide⟩
  · exact ⟨44, by decide⟩
  · exact ⟨39, by decide⟩
  · exact ⟨49, by decide⟩
  · exact ⟨38, by decide⟩
  · exact ⟨51, by decide⟩
  · exact ⟨47, by decide⟩
  · exact ⟨30, by decide⟩
