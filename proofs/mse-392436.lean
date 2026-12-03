import OMAStatements.S_mse_392436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_392436.main := by
  intro G _ p _ H K hH hK
  haveI : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact (Fact.out : p.Prime).ne_zero)
  haveI : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact (Fact.out : p.Prime).ne_zero)
  have hd : Nat.card (H ⊓ K : Subgroup G) ∣ p := by
    rw [← hH]
    exact Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hd with h1 | h1
  · left
    exact Subgroup.card_eq_one.1 h1
  · right
    have hHK : H ⊓ K = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
    have hKK : H ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
    exact hHK.symm.trans hKK
