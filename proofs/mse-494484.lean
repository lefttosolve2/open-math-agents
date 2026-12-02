import OMAStatements.S_mse_494484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_494484.main := by
  intro α A B C D x hx
  simp only [Set.mem_union, Set.mem_inter_iff] at hx ⊢
  tauto
