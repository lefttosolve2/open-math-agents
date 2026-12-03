import OMAReductions.R_oeis_a210650_R1
import Mathlib

-- READY step oeis-a210650.R1.H1 | PR 124708 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a210650

set_option maxHeartbeats 8000000 in
theorem H1 : OMA.R_oeis_a210650_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · exact ⟨3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · exact ⟨2, by norm_num, by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · exact ⟨1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨3, by norm_num, by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · exact ⟨3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨5, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · exact ⟨5, by norm_num, by norm_num, Or.inl (by norm_num)⟩

end LB5a210650

theorem OMA.solution : OMA.R_oeis_a210650_R1.H1 := LB5a210650.H1
