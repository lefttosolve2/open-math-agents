import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R14.H2.R3.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R3.H2.R14.H2.R3.H3.R2
-- Credit: @msw0696
-- H3 := ∀ p e : ℕ, 0 < e → padicValNat 2 (p ^ e + 1) ≤ if Odd e then padicValNat 2 (p + 1) else 1
--
-- Even `p`: `p ^ e + 1` is odd. Odd `p`, even `e`: `p ^ e + 1` is `2` modulo `4`. Odd `p`, odd `e`:
-- `p ^ e + 1 = (p + 1) * m` with `m` odd, by induction on `e` in steps of two.

namespace OMA.E1052b

lemma val_two_of_odd (m : ℕ) (hm : m % 2 = 1) : padicValNat 2 m = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

lemma val_two_of_mod_four (n : ℕ) (h : n % 4 = 2) : padicValNat 2 n = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hm : m % 2 = 1 := by omega
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by norm_num) hm0, val_two_of_odd m hm]
  simp

lemma odd_sq_pow_mod_four (p k : ℕ) (hodd : p % 2 = 1) : p ^ (2 * k) % 4 = 1 := by
  have hsq : p * p % 4 = 1 := by
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4 <;> simp [Nat.mul_mod, h4]
  rw [pow_mul, pow_two, Nat.pow_mod, hsq]
  simp

lemma odd_quotient (p : ℕ) (hodd : p % 2 = 1) :
    ∀ k : ℕ, ∃ m : ℕ, m % 2 = 1 ∧ p ^ (2 * k + 1) + 1 = (p + 1) * m := by
  intro k
  induction k with
  | zero => exact ⟨1, by norm_num, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm, hk⟩ := ih
    have hpm : (p * m) % 2 = 1 := by simp [Nat.mul_mod, hodd, hm]
    obtain ⟨t, ht⟩ : ∃ t, p * m = t + 1 := ⟨p * m - 1, by omega⟩
    have ht2 : t % 2 = 0 := by omega
    refine ⟨p * t + 1, ?_, ?_⟩
    · have : (p * t) % 2 = 0 := by simp [Nat.mul_mod, ht2]
      omega
    · have hkz : (p : ℤ) ^ (2 * k + 1) + 1 = ((p : ℤ) + 1) * (m : ℤ) := by exact_mod_cast hk
      have htz : (p : ℤ) * (m : ℤ) = (t : ℤ) + 1 := by exact_mod_cast ht
      have goal : (p : ℤ) ^ (2 * (k + 1) + 1) + 1 = ((p : ℤ) + 1) * ((p : ℤ) * (t : ℤ) + 1) := by
        linear_combination (p : ℤ) ^ 2 * hkz + (p : ℤ) * ((p : ℤ) + 1) * htz
      exact_mod_cast goal

end OMA.E1052b

open OMA.E1052b in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R2.H3 := by
  intro p e he
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · -- even base: the value is odd
    have hpe : p ^ e % 2 = 0 := by
      rw [Nat.pow_mod, hp]
      simp [Nat.zero_pow he]
    rw [val_two_of_odd _ (by omega)]
    exact Nat.zero_le _
  · rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · -- even exponent
      have hk : ¬ Odd (k + k) := by
        rw [Nat.not_odd_iff_even]
        exact ⟨k, rfl⟩
      rw [if_neg hk]
      have h1 : p ^ (k + k) % 4 = 1 := by
        rw [← two_mul]
        exact odd_sq_pow_mod_four p k hp
      rw [val_two_of_mod_four _ (by omega)]
    · -- odd exponent
      have hk : Odd (2 * k + 1) := ⟨k, rfl⟩
      rw [if_pos hk]
      obtain ⟨m, hm, hfac⟩ := odd_quotient p hp k
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      rw [hfac, padicValNat.mul (by omega) hm0, val_two_of_odd m hm]
      simp
