import OMAStatements.S_mse_2670182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2670182.main := by
  intro G _ H K hp
  haveI : Finite H := Nat.finite_of_card_ne_zero hp.ne_zero
  have hd : Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card H := Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).mp hd with h1 | h2
  · exact Or.inr (Subgroup.eq_bot_of_card_eq _ h1)
  · left
    have e := Subgroup.eq_of_le_of_card_ge (inf_le_left : H ⊓ K ≤ H) h2.ge
    exact e.symm.le.trans inf_le_right
