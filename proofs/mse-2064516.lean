import OMAStatements.S_mse_2064516
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2064516.main := by
  intro G _ H K hH hK
  have h1 : Nat.card ↥(H ⊓ K) ∣ 12 := by
    rw [← hH]
    exact Subgroup.card_dvd_of_le inf_le_left
  have h2 : Nat.card ↥(H ⊓ K) ∣ 5 := by
    rw [← hK]
    exact Subgroup.card_dvd_of_le inf_le_right
  have h3 : Nat.card ↥(H ⊓ K) = 1 := by simpa using Nat.dvd_gcd h1 h2
  exact Subgroup.card_eq_one.mp h3
