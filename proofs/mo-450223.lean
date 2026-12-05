import OMAStatements.S_mo_450223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ h
  have hc : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have h3 : 3 ∣ Nat.card Fˣ := by
    rw [Nat.card_units (α := F), hc]; omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
  have hx3 : (x : F) ^ 3 = 1 := by
    have h1 := pow_orderOf_eq_one x
    rw [hx] at h1
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have hx1 : (x : F) ≠ 1 := by
    intro h1
    have h2 : x = 1 := Units.ext h1
    rw [h2, orderOf_one] at hx
    omega
  have hq : (x : F) ^ 2 + x + 1 = 0 := by
    have h1 : ((x : F) - 1) * ((x : F) ^ 2 + x + 1) = 0 := by linear_combination hx3
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (sub_eq_zero.mp h2) hx1
    · exact h2
  exact ⟨12 * (2 * (x : F) + 1), by linear_combination (-576 : F) * hq⟩
