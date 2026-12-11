import OMAStatements.S_mse_2370052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2370052.main := by
  intro a b c d ha ha9 hb hc hd hp
  have h11 : 11 ∣ a * 10000001 + b * 1000010 + c * 100100 + d * 11000 := by omega
  have := (Nat.dvd_prime hp).mp h11
  omega
