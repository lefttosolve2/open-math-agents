import OMAStatements.S_mse_511902
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_511902.main := by
  intro G _ K g
  have hinj : Function.Injective (fun x : G => g * x * g⁻¹) := fun a b h => by simpa using h
  exact (Nat.card_congr (Equiv.Set.image _ K hinj)).symm
