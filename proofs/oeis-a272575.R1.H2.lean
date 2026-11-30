import OMAReductions.R_oeis_a272575_R1
import Mathlib

-- READY step oeis-a272575.R1.H2 | PR 127667 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a272575

open OMA.S_oeis_a272575

set_option maxRecDepth 100000 in
theorem H2 : OMA.R_oeis_a272575_R1.H2 := by
  intro m hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨by norm_num, 1, 2, by norm_num, by norm_num⟩, 0, 1, by decide⟩
  · exact ⟨⟨by norm_num, 2, 2, by norm_num, by norm_num⟩, 1, 4, by decide⟩
  · exact ⟨⟨by norm_num, 2, 3, by norm_num, by norm_num⟩, 0, 6, by decide⟩
  · exact ⟨⟨by norm_num, 3, 2, by norm_num, by norm_num⟩, 1, 6, by decide⟩
  · exact ⟨⟨by norm_num, 4, 2, by norm_num, by norm_num⟩, 4, 7, by decide⟩
  · exact ⟨⟨by norm_num, 6, 2, by norm_num, by norm_num⟩, 3, 9, by decide⟩
  · exact ⟨⟨by norm_num, 12, 2, by norm_num, by norm_num⟩, 0, 12, by decide⟩
  · exact ⟨⟨by norm_num, 10, 3, by norm_num, by norm_num⟩, 7, 16, by decide⟩
  · exact ⟨⟨by norm_num, 40, 2, by norm_num, by norm_num⟩, 4, 17, by decide⟩
  · exact ⟨⟨by norm_num, 3864, 2, by norm_num, by norm_num⟩, 12, 36, by decide⟩

end LB5a272575

theorem OMA.solution : OMA.R_oeis_a272575_R1.H2 := LB5a272575.H2
