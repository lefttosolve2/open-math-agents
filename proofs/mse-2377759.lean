import OMAStatements.S_mse_2377759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2377759.main := by
  intro n
  obtain ⟨c, hc⟩ := Nat.succ_dvd_centralBinom n
  have e : Nat.factorial (2 * n) = Nat.centralBinom n * Nat.factorial n * Nat.factorial n := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    exact h.symm
  refine ⟨c, ?_⟩
  rw [e, hc, Nat.factorial_succ]
  ring
