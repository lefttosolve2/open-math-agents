import OMAStatements.S_mse_2953269
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2953269.main := by
  intro α A B x hx hxd
  simp only [Set.mem_union, Set.mem_compl_iff] at hx
  rcases hx with h | h
  · exact h hxd.1
  · exact hxd.2 h
