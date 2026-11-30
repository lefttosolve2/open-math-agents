import OMAStatements.S_mo_226832
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic

-- Problem: algebraic structure of Integral Steenrod squares (MathOverflow 226832)
-- Credit: @yhay81
-- n = b - c - 1 is even and k = a - 2c is odd. If n = m + 1 then
-- (m + 1) binom(m, k - 1) = binom(m + 1, k) k, so 2 ∣ binom(n, k) k, and k is odd.
-- If n = 0 then binom(0, k) = 0 as k ≥ 1.

namespace OMA.P226832

theorem sol :
    ∀ a b c : ℕ, Odd a → Odd b → Even c → a < 2 * b → 2 * c ≤ a →
      2 ∣ (b - c - 1).choose (a - 2 * c) := by
  intro a b c ha hb hc hab hca
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', rfl⟩ := hc
  obtain ⟨j, hj⟩ : ∃ j, 2 * (c' + c') + 1 + 2 * j = 2 * a' + 1 := ⟨a' - (c' + c'), by omega⟩
  have hk : 2 * a' + 1 - 2 * (c' + c') = 2 * j + 1 := by omega
  rw [hk]
  rcases Nat.eq_zero_or_pos (2 * b' + 1 - (c' + c') - 1) with h0 | hpos
  · rw [h0, Nat.choose_zero_succ]; exact Nat.dvd_zero 2
  · obtain ⟨m, hm⟩ : ∃ m, 2 * b' + 1 - (c' + c') - 1 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hmeven : 2 ∣ m + 1 := ⟨b' - c', by omega⟩
    rw [hm]
    have e := Nat.add_one_mul_choose_eq m (2 * j)
    have h2 : 2 ∣ (m + 1).choose (2 * j + 1) * (2 * j + 1) := by
      rw [← e]; exact Dvd.dvd.mul_right hmeven _
    have hcop : Nat.Coprime 2 (2 * j + 1) := by
      rw [Nat.coprime_comm, Nat.coprime_two_right]
      exact ⟨j, rfl⟩
    exact hcop.dvd_of_dvd_mul_right h2

end OMA.P226832

theorem OMA.solution : type_of% @OMA.S_mo_226832.main := OMA.P226832.sol
