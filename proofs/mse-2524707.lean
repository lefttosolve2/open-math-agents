import OMAStatements.S_mse_2524707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2524707.main := by
  intro a h1 hrec
  have hpos : ∀ n, 1 ≤ n → 0 < a n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [h1]
      norm_num
    | succ n hn ih =>
      rw [hrec n hn]
      exact div_pos (by linarith) (by linarith)
  intro n hn
  have ha := hpos n hn
  rw [hrec n hn, div_lt_iff₀ (by linarith)]
  nlinarith
