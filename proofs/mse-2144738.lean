import OMAStatements.S_mse_2144738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2144738.main := by
  intro α A B C h1 h2
  ext x
  have a1 := Set.ext_iff.mp h1 x
  have a2 := Set.ext_iff.mp h2 x
  simp only [Set.mem_diff, Set.mem_inter_iff] at a1 a2
  tauto
