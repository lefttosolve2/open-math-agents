import OMAStatements.S_mse_527563
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_527563.main := by
  intro a b ha hb
  rcases Nat.even_or_odd (Nat.gcd a b) with h | h
  · exfalso
    have h2 : 2 ∣ a := (even_iff_two_dvd.1 h).trans (Nat.gcd_dvd_left a b)
    rcases ha with ⟨k, hk⟩
    omega
  · exact h
