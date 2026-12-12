import OMAStatements.S_mse_345985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_345985.main := by
  intro n hn
  apply Equiv.Perm.not_isSolvable (Fin n)
  rw [Cardinal.mk_fin]
  exact_mod_cast hn
