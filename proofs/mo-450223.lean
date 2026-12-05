import OMAStatements.S_mo_450223
import Mathlib

-- Proof against a statement another account has sent (pull request 138033); not merged yet.

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hq
  classical
  have h3 : 3 ∣ Fintype.card (Units F) := by
    rw [Fintype.card_units]
    omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 h3
  set ω : F := (g : F) with hω
  have hpow : ω ^ 3 = 1 := by
    rw [hω, ← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
  have hne : ω ≠ 1 := by
    intro h
    have : g = 1 := Units.ext (by rw [← hω, h, Units.val_one])
    rw [this, orderOf_one] at hg
    norm_num at hg
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    have h0 : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hpow
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  exact ⟨12 * (2 * ω + 1), by linear_combination (-576 : F) * hsum⟩
