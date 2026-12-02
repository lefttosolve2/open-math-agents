import OMAStatements.S_mse_26288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_26288.main := by
  intro G H _ _ f hc
  rw [Subgroup.index_ker] at hc
  have hd : Nat.card f.range ∣ Nat.card H := Subgroup.card_subgroup_dvd_card f.range
  exact Subgroup.card_eq_one.1 (Nat.Coprime.eq_one_of_dvd hc hd)
