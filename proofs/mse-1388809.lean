import OMAStatements.S_mse_1388809
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1388809.main := by
  intro n
  obtain ⟨c, hc⟩ := Nat.succ_dvd_centralBinom n
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose, hc] at h
  exact ⟨c, by rw [← h, Nat.factorial_succ]; ring⟩
