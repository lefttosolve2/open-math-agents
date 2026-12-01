import OMAReductions.R_oeis_a341861_R1
import Mathlib

-- READY step oeis-a341861.R1.H1 | PR 115574 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a341861

theorem H1 : OMA.R_oeis_a341861_R1.H1 := by
  intro p hp hpr h3
  interval_cases p
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)

end LB5a341861

theorem OMA.solution : OMA.R_oeis_a341861_R1.H1 := LB5a341861.H1
