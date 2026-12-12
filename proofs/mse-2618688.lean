import OMAStatements.S_mse_2618688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2618688.main := by
  intro n hn hnp hp
  have hn2 : 0 < n ^ 2 := by positivity
  have hq : (n ^ 2 + 1).minFac.Prime := Nat.minFac_prime (Nat.ne_of_gt (by omega))
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n ^ 2 + 1) hnp
  have hpn : (n ^ 2 + 1).minFac ≤ n := by
    by_contra h
    push_neg at h
    nlinarith
  have hd1 : (n ^ 2 + 1).minFac ∣ n ^ 2 + 1 := Nat.minFac_dvd _
  have hd2 : (n ^ 2 + 1).minFac ∣ n.factorial := Nat.dvd_factorial hq.pos hpn
  have hd : (n ^ 2 + 1).minFac ∣ n.factorial + n ^ 2 + 1 := by
    rw [add_assoc]; exact dvd_add hd2 hd1
  rcases Nat.Prime.eq_one_or_self_of_dvd hp _ hd with h | h
  · exact hq.one_lt.ne' h
  · nlinarith [Nat.factorial_pos n]
