import OMAStatements.S_mse_247566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_247566.main := by
  intro n h2 hn
  refine ⟨n.minFac, (Nat.minFac_prime (by omega)).two_le, ?_, Nat.minFac_dvd n⟩
  have h := Nat.minFac_sq_le_self (by omega) hn
  rw [pow_two] at h
  exact h
