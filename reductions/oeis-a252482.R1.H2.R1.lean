import OMAReductions.R_oeis_a252482_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adapted from upstream PR #132649 by Haruzame0 (Apache-2.0). The ten-digit periodic sieve is specialized to the second official residue list. The surviving cases are split modulo four. -/

namespace OMA.R_oeis_a252482_R1_H2_R1

private theorem cycle : 12 ^ (10 + 7812500) % 10 ^ 10 = 12 ^ 10 % 10 ^ 10 := by
  have p500 : 12 ^ 500 % 10 ^ 10 = 2739429376 := by decide +kernel
  have p2500 : 12 ^ 2500 % 10 ^ 10 = 548709376 := by
    rw [show (2500 : ℕ) = 500 * 5 by decide, pow_mul, Nat.pow_mod, p500]
    decide +kernel
  have p12500 : 12 ^ 12500 % 10 ^ 10 = 5595109376 := by
    rw [show (12500 : ℕ) = 2500 * 5 by decide, pow_mul, Nat.pow_mod, p2500]
    decide +kernel
  have p62500 : 12 ^ 62500 % 10 ^ 10 = 827109376 := by
    rw [show (62500 : ℕ) = 12500 * 5 by decide, pow_mul, Nat.pow_mod, p12500]
    decide +kernel
  have p312500 : 12 ^ 312500 % 10 ^ 10 = 6987109376 := by
    rw [show (312500 : ℕ) = 62500 * 5 by decide, pow_mul, Nat.pow_mod, p62500]
    decide +kernel
  have p1562500 : 12 ^ 1562500 % 10 ^ 10 = 7787109376 := by
    rw [show (1562500 : ℕ) = 312500 * 5 by decide, pow_mul, Nat.pow_mod, p312500]
    decide +kernel
  have p7812500 : 12 ^ 7812500 % 10 ^ 10 = 1787109376 := by
    rw [show (7812500 : ℕ) = 1562500 * 5 by decide, pow_mul, Nat.pow_mod, p1562500]
    decide +kernel
  rw [pow_add, Nat.mul_mod, p7812500]
  decide +kernel

private theorem step (n : ℕ) (h : 10 ≤ n) :
    12 ^ (n + 7812500) % 10 ^ 10 = 12 ^ n % 10 ^ 10 := by
  obtain ⟨c, rfl⟩ : ∃ c, n = 10 + c := ⟨n - 10, by omega⟩
  rw [show 10 + c + 7812500 = (10 + 7812500) + c by ring,
    pow_add, Nat.mul_mod, cycle, ← Nat.mul_mod, ← pow_add]

private theorem iterate (a q : ℕ) (ha : 10 ≤ a) :
    12 ^ (a + 7812500 * q) % 10 ^ 10 = 12 ^ a % 10 ^ 10 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 7812500 * (q + 1) = a + 7812500 * q + 7812500 by ring, step _ (by omega), ih]

private theorem reduce_suffix (n : ℕ) (hn : 10 ≤ n) :
    12 ^ n % 10 ^ 10 = 12 ^ (7812500 + n % 7812500) % 10 ^ 10 := by
  rw [← step n hn,
    show n + 7812500 = (7812500 + n % 7812500) + 7812500 * (n / 7812500) by omega,
    iterate _ _ (by omega)]

private theorem success (n : ℕ) (hn : 26 < n) (i : ℕ) (hi : i < 10)
    (h : (12 ^ (7812500 + n % 7812500) % 10 ^ 10) / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 (12 ^ n) := by
  apply OMA.R_oeis_a252482_R1.digit_mem i
  · calc
      10 ^ (i + 1) ≤ 10 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 12 ^ 27 := by norm_num
      _ ≤ 12 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have he : 12 ^ n / 10 ^ i % 10 = (12 ^ n % 10 ^ 10) / 10 ^ i % 10 := by
      have hd : 10 ^ i * 10 ∣ 10 ^ 10 := by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow _ (by omega)
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (12 ^ n % 10 ^ 10),
        Nat.mod_mod_of_dvd _ hd]
    rw [he, reduce_suffix n (by omega)]
    exact h

/-- Ten-digit survivors with n mod 4 equal to 0 or 1. -/
def H1 : Prop := ∀ n : ℕ, 26 < n → n % 500 ∈ ([125, 126, 128, 129, 130, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 148, 149, 150, 151, 152, 154, 155, 159, 160, 161, 162, 163, 164, 165, 166, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180, 181, 182, 183, 184, 185, 186, 191, 192, 193, 194, 195, 196, 197, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 216, 217, 221, 222, 223, 224, 225, 226, 228, 229, 230, 233, 236, 239, 240, 241, 242, 243, 246, 248, 249, 251, 252, 253, 254] : List ℕ) →
    n % 4 < 2 →
    (∀ i : ℕ, i < 10 → (12 ^ (7812500 + n % 7812500) % 10 ^ 10) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (12 ^ n)

/-- Ten-digit survivors with n mod 4 equal to 2 or 3. -/
def H2 : Prop := ∀ n : ℕ, 26 < n → n % 500 ∈ ([125, 126, 128, 129, 130, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 148, 149, 150, 151, 152, 154, 155, 159, 160, 161, 162, 163, 164, 165, 166, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180, 181, 182, 183, 184, 185, 186, 191, 192, 193, 194, 195, 196, 197, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 216, 217, 221, 222, 223, 224, 225, 226, 228, 229, 230, 233, 236, 239, 240, 241, 242, 243, 246, 248, 249, 251, 252, 253, 254] : List ℕ) →
    2 ≤ n % 4 →
    (∀ i : ℕ, i < 10 → (12 ^ (7812500 + n % 7812500) % 10 ^ 10) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (12 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a252482_R1.H2 := by
  intro hlo hhi n hk hm
  by_cases h : ∃ i : ℕ, i < 10 ∧ (12 ^ (7812500 + n % 7812500) % 10 ^ 10) / 10 ^ i % 10 = 0
  · obtain ⟨i, hi, hd⟩ := h
    exact success n hk i hi hd
  · have noDigit i hi hd := h ⟨i, hi, hd⟩
    by_cases hh : n % 4 < 2
    · exact hlo n hk hm hh noDigit
    · exact hhi n hk hm (by omega) noDigit

end OMA.R_oeis_a252482_R1_H2_R1
