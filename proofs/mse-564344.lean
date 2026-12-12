import OMAStatements.S_mse_564344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_564344.main := by
  intro G _ _ m g hc hg
  have h1 : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hg
  have h2 : orderOf g ∣ Fintype.card G := by
    first
      | exact orderOf_dvd_card
      | (rw [← Nat.card_eq_fintype_card]; exact orderOf_dvd_natCard g)
  have h3 : orderOf g ∣ Nat.gcd m (Fintype.card G) := Nat.dvd_gcd h1 h2
  rw [hc.gcd_eq_one] at h3
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)
