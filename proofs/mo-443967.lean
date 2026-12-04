import OMAStatements.S_mo_443967
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  have : commutator G ≤ χ.ker := Abelianization.commutator_subset_ker χ
  exact this hg
