import OMAStatements.S_mse_302559
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_302559.main := by
  intro n h1 hnp hlt
  have hpp : n.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd n
  have hq' : n / n.minFac = q := by
    exact Nat.div_eq_of_eq_mul_left hpp.pos (by rw [mul_comm]; exact hq)
  rw [hq']
  by_contra hqn
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    omega
  have hq1 : q ≠ 1 := by
    rintro rfl
    rw [mul_one] at hq
    exact hnp (by rw [hq]; exact hpp)
  have hqd : q ∣ n := Dvd.intro_left _ hq.symm
  have hmq : n.minFac ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le (dvd_trans (Nat.minFac_dvd q) hqd)
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hqn
  have h2 : n.minFac ^ 2 ≤ q := le_trans (Nat.pow_le_pow_left hmq 2) hsq
  have h3 : n.minFac ^ 3 ≤ n.minFac * q := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ h2
  omega
