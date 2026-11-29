import OMAStatements.S_mo_351734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351734.main := by
  intro F E _ _ _ _ α
  have hd : (minpoly F α).natDegree ∣ Module.finrank F E :=
    minpoly.degree_dvd (IsIntegral.of_finite F α)
  exact ⟨Nat.le_of_dvd Module.finrank_pos hd, hd⟩
