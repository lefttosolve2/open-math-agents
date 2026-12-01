import OMAReductions.R_oeis_a263977_R1
import Mathlib

-- READY step oeis-a263977.R1.H1 | PR 116185 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a263977

theorem H1 : OMA.R_oeis_a263977_R1.H1 := by
  intro k hk hk0 he
  interval_cases k
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨59, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨59, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩

end LB5a263977

theorem OMA.solution : OMA.R_oeis_a263977_R1.H1 := LB5a263977.H1
