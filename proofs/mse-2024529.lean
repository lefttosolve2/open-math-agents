import OMAStatements.S_mse_2024529
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2024529.main := by
  intro G _ _ g h
  have hc : Nat.card (Subgroup.zpowers g) = Nat.card G := by rw [Nat.card_zpowers]; exact h
  first | exact Subgroup.eq_top_of_card_eq _ hc | exact Subgroup.eq_top_of_card_eq hc
