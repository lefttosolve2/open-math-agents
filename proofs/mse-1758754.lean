import OMAStatements.S_mse_1758754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1758754.main := by
  intro G _ P Q p q hp hq hPQ hP hQ
  haveI : Finite P := Nat.finite_of_card_ne_zero (by rw [hP]; exact hp.ne_zero)
  haveI : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; exact hq.ne_zero)
  have h1 : Nat.card (P ⊓ Q : Subgroup G) ∣ p := by
    rw [← hP]
    exact Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).mp h1 with h | h
  · exact Subgroup.card_eq_one.mp h
  · exfalso
    have e1 : P ⊓ Q = P := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, hP])
    have hle : P ≤ Q := by
      rw [← e1]
      exact inf_le_right
    have h2 : p ∣ q := by
      rw [← hP, ← hQ]
      exact Subgroup.card_dvd_of_le hle
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
    exact hPQ (Subgroup.eq_of_le_of_card_ge hle (by rw [hP, hQ, hpq]))
