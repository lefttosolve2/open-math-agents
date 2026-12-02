import OMAStatements.S_mo_386592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386592.main := by
  intro a b h
  have e : Set.range ![a, b] = ({a, b} : Set (MvPolynomial (Fin 2) ℂ)) := by
    rw [Matrix.range_cons_cons_empty]
  rw [← e]
  exact ⟨h.aevalEquiv.symm⟩

