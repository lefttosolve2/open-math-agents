import OMAStatements.S_mo_282120
import Mathlib

open OMA.S_mo_282120

theorem OMA.solution : type_of% @OMA.S_mo_282120.main := by
  letI (p : T → Prop) [DecidablePred p] : Decidable (∀ x, p x) := Fintype.decidableForallFintype
  letI (p : T → Prop) [DecidablePred p] : Decidable (∃ x, p x) := Fintype.decidableExistsFintype
  decide