import OMAStatements.S_mse_36668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_36668.main := by
  intro α A B C x hx
  simp only [Set.mem_union, Set.mem_inter_iff] at hx ⊢
  tauto
