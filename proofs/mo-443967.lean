import OMAStatements.S_mo_443967
import Mathlib

open OMA.S_mo_443967


theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  exact Abelianization.commutator_subset_ker χ hg
