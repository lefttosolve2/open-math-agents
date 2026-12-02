import OMAStatements.S_mo_118460
import Mathlib

/-!
This is `Fintype.card_perm` with `Fintype.card (Fin n) = n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_118460.main :=
  fun n => by simp [Fintype.card_perm]
