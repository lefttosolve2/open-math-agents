import OMAStatements.S_mse_195614
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_195614.main := by
  intro p hp
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  refine ⟨Multiplicative (ZMod (p ^ 2)), inferInstance, ?_⟩
  rw [Subgroup.center_eq_top, Subgroup.card_top]
  simp [Nat.card_eq_fintype_card]
