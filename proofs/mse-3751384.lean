import OMAStatements.S_mse_3751384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3751384.main := by
  rw [Nat.card_eq_fintype_card]
  first
    | decide
    | (rw [Sym.card_sym_eq_choose]; simp [Nat.choose])
