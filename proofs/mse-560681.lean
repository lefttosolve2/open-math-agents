import OMAStatements.S_mse_560681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_560681.main := by
  intro G _ _ N h
  have hpos : 0 < Nat.card N := Nat.card_pos
  have hi : N.index = 2 := by
    have e := N.card_mul_index
    rw [h] at e
    exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  exact Subgroup.normal_of_index_eq_two hi
