import OMAStatements.S_mse_2616563
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2616563.main := by
  intro n hn hp
  by_contra hq
  have h1 : 2 ≤ n ^ 2 + 1 := by nlinarith
  have hq2 := Nat.minFac_sq_le_self (by omega : 0 < n ^ 2 + 1) hq
  have hqp := Nat.minFac_prime (show n ^ 2 + 1 ≠ 1 by omega)
  have hqd := Nat.minFac_dvd (n ^ 2 + 1)
  have hle := Nat.minFac_le (by omega : 0 < n ^ 2 + 1)
  have hqn : Nat.minFac (n ^ 2 + 1) ≤ n := by nlinarith
  have hqf : Nat.minFac (n ^ 2 + 1) ∣ Nat.factorial n := Nat.dvd_factorial hqp.pos hqn
  have hsum : Nat.minFac (n ^ 2 + 1) ∣ Nat.factorial n + (n ^ 2 + 1) := dvd_add hqf hqd
  have hf := Nat.factorial_pos n
  rcases hp.eq_one_or_self_of_dvd _ hsum with h | h
  · exact hqp.one_lt.ne' h
  · omega
