import OMAStatements.S_mse_1560043
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1560043.main := by
  intro α A B
  constructor
  · rintro rfl
    rfl
  · intro h
    apply Set.Subset.antisymm
    · exact Set.prod_self_subset_prod_self.mp h.le
    · exact Set.prod_self_subset_prod_self.mp h.ge
