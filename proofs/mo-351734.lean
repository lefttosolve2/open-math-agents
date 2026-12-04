import OMAStatements.S_mo_351734
import Mathlib

-- The degree of the minimal polynomial divides the degree of the extension
-- (minpoly.degree_dvd), and the extension degree is positive.

theorem OMA.solution : type_of% @OMA.S_mo_351734.main := by
  intro F E _ _ _ _ α
  have h : (minpoly F α).natDegree ∣ Module.finrank F E :=
    minpoly.degree_dvd (Algebra.IsIntegral.isIntegral α)
  exact ⟨Nat.le_of_dvd Module.finrank_pos h, h⟩
