import OMAStatements.S_mo_323963
import Mathlib

open OMA.S_mo_323963 in
theorem OMA.solution : type_of% @OMA.S_mo_323963.main := by
  intro n hn
  have h : ∀ m : Fin 25, (b m).den = 1 := by decide +kernel
  have := h ⟨n, by omega⟩
  exact ⟨(b n).num, (Rat.coe_int_num_of_den_eq_one this).symm⟩
