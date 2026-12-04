import OMAStatements.S_mse_362925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_362925.main := by
  intro k n hk
  induction n with
  | zero =>
    obtain ⟨m, rfl⟩ := hk
    exact ⟨m, by ring⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ : Odd (k ^ (2 ^ n)) := hk.pow
    have e : k ^ (2 ^ (n + 1)) - 1 = (k ^ (2 ^ n) - 1) * (k ^ (2 ^ n) + 1) := by
      rw [pow_succ, pow_mul]
      ring
    rw [e, pow_succ]
    exact mul_dvd_mul ih ⟨m + 1, by rw [hm]; ring⟩
