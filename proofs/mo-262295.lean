import OMAStatements.S_mo_262295
import Mathlib

open OMA.S_mo_262295

theorem OMA.solution : type_of% @OMA.S_mo_262295.main := by
  intro S a t
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, Complex.norm_exp]
  simp
