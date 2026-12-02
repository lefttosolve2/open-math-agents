import OMAStatements.S_mse_2228320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2228320.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => first | decide | norm_num [Nat.choose] | simp [Nat.choose]
  | succ n hn ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    by_contra hcon
    push_neg at hcon
    have h1 : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) ≤ (n + 1) * 3 ^ (n + 1) := Nat.mul_le_mul_left _ hcon
    have h2 : 2 * (2 * n + 1) * 3 ^ n < 2 * (2 * n + 1) * Nat.choose (2 * n) n := Nat.mul_lt_mul_of_pos_left ih (by omega)
    have h3 : 3 * (n + 1) * 3 ^ n ≤ 2 * (2 * n + 1) * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ] at h1
    nlinarith [h, h1, h2, h3]
