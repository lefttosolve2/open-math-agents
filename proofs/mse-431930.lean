import OMAStatements.S_mse_431930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_431930.main := by
  intro n hn hnp
  exact ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, Nat.minFac_sq_le_self (by omega) hnp⟩
