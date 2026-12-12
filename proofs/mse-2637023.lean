import OMAStatements.S_mse_2637023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2637023.main := by
  intro S T hS hT
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h4 := Submodule.finrank_le (S ⊔ T)
  simp at h4
  omega
