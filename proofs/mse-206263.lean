import OMAStatements.S_mse_206263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_206263.main := by
  intro G _ a b h ha
  have h7 : a ^ 7 = 1 := by
    rw [← ha]
    exact pow_orderOf_eq_one a
  have hc : Commute (a ^ 3) b := h
  have hc5 := hc.pow_left 5
  have e : (a ^ 3) ^ 5 = a := by
    calc (a ^ 3) ^ 5 = (a ^ 7) ^ 2 * a := by group
      _ = a := by rw [h7]; group
  rw [e] at hc5
  exact hc5
