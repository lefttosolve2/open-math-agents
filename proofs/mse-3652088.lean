import OMAStatements.S_mse_3652088
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3652088.main := by
  intro α A B C h
  ext x
  simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, hb⟩, hc⟩
  exact hb (h hc)
