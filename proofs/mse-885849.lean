import OMAStatements.S_mse_885849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_885849.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : (3 : ℤ) ^ (3 ^ (n + 1)) = ((3 : ℤ) ^ (3 ^ n)) ^ 3 := by rw [pow_succ, pow_mul]
    obtain ⟨k, hk⟩ := ih
    have hx : (3 : ℤ) ^ (3 ^ n) = 7 * k - 8 := by linarith
    rw [e, hx]
    exact ⟨49 * k ^ 3 - 168 * k ^ 2 + 192 * k - 72, by ring⟩
