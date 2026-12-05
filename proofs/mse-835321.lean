import OMAStatements.S_mse_835321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_835321.main := by
  intro a h1 h2 hrec
  have key : ∀ n, 1 ≤ n → a n < (7 / 4) ^ n ∧ a (n + 1) < (7 / 4) ^ (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      norm_num [h1, h2]
    | succ k hk ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, hrec k hk]
      have hp : (0 : ℝ) < (7 / 4) ^ k := by positivity
      have e1 : ((7 : ℝ) / 4) ^ (k + 1) = (7 / 4) ^ k * (7 / 4) := pow_succ _ _
      have e2 : ((7 : ℝ) / 4) ^ (k + 2) = (7 / 4) ^ k * (49 / 16) := by
        rw [pow_add]
        norm_num
      rw [e1] at ih
      rw [e2]
      nlinarith [ih.1, ih.2]
  intro n hn
  exact (key n hn).1
