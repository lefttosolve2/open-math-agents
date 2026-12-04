import OMAStatements.S_mse_1767455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1767455.main := by
  intro n w h0 hn
  by_contra hc
  push_neg at hc
  have hall : ∀ i, i ≤ n → w i = true := by
    intro i hi
    induction i with
    | zero => exact h0
    | succ k ih =>
      have := hc k (by omega) (ih (by omega))
      simpa using this
  rw [hall n le_rfl] at hn
  simp at hn
