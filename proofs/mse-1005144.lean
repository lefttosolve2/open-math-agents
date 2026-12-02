import OMAStatements.S_mse_1005144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1005144.main := by
  intro p hp h3
  haveI := Fact.mk hp
  have h := ZMod.pow_card (2 : ZMod p)
  have h' : ((2 ^ p : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by
    push_cast
    exact h
  have h'' := (ZMod.natCast_eq_natCast_iff _ _ _).mp h'
  unfold Nat.ModEq at h''
  rw [h'']
  exact Nat.mod_eq_of_lt (by omega)
