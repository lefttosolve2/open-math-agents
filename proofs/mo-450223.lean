import OMAStatements.S_mo_450223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hF
  classical
  have h3 : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hω3 : ω ^ 3 = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
  have hω1 : ω ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hω
    norm_num at hω
  have hw3 : (ω : F) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hω3, Units.val_one]
  have hw1 : (ω : F) ≠ 1 := fun h => hω1 (Units.val_eq_one.mp h)
  have hq : (ω : F) ^ 2 + ω + 1 = 0 := by
    have : ((ω : F) - 1) * ((ω : F) ^ 2 + ω + 1) = 0 := by linear_combination hw3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hw1
    · exact h
  exact ⟨12 * (2 * (ω : F) + 1), by linear_combination (-576 : F) * hq⟩
