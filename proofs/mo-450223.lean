import OMAStatements.S_mo_450223
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hq
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have h3 : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hω3 : ω ^ 3 = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
  have hω1 : ω ≠ 1 := by
    intro h; rw [h, orderOf_one] at hω; norm_num at hω
  set w : F := (ω : F) with hw
  have hw3 : w ^ 3 = 1 := by rw [hw, ← Units.val_pow_eq_pow_val, hω3, Units.val_one]
  have hw1 : w - 1 ≠ 0 := by
    intro h
    apply hω1
    ext
    rw [Units.val_one, ← hw]
    linear_combination h
  have hq : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hw1
    · exact h
  exact ⟨12 * (2 * w + 1), by linear_combination (-576) * hq⟩
