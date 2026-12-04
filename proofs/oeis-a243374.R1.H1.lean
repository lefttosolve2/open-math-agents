import OMAReductions.R_oeis_a243374_R1
import Mathlib

-- READY step oeis-a243374.R1.H1 | PR 125410 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a243374

open OMA.S_oeis_a243374

set_option maxHeartbeats 8000000 in
theorem H1 : OMA.R_oeis_a243374_R1.H1 := by
  intro n hn hpos hmod
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨7, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨7, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨13, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨11, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨27, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨7, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨7, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨9, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨39, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨9, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨19, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨51, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨7, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨49, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨9, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨17, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨19, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨9, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨7, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨23, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨11, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨77, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨33, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨109, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨11, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨7, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨51, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨39, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨21, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨59, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨21, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨47, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨9, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨7, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨9, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨19, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨29, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨37, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨149, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨7, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨21, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨13, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨17, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨3, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨1, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · omega
  · omega
  · exact ⟨27, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega
  · exact ⟨9, by norm_num, by norm_num [cat], by norm_num [cat]⟩
  · omega

end LB5a243374

theorem OMA.solution : OMA.R_oeis_a243374_R1.H1 := LB5a243374.H1
