import OMAStatements.S_mo_450223
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hF
  classical
  have h3 : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]; omega
  have := Fact.mk Nat.prime_three
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hg3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hω3 : (g : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hg3, Units.val_one]
  have hω1 : (g : F) ≠ 1 := by
    intro h
    have : g = 1 := Units.ext (by simpa using h)
    rw [this, orderOf_one] at hg
    norm_num at hg
  have hq : (g : F)^2 + (g : F) + 1 = 0 := by
    have : ((g : F) - 1) * ((g : F)^2 + (g : F) + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hω1
    · exact h
  exact ⟨12 * (2 * (g : F) + 1), by linear_combination (-576) * hq⟩
