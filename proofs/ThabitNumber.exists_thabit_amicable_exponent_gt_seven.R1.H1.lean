import OMAReductions.R_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1
import Mathlib

-- Proof of ThabitNumber.exists_thabit_amicable_exponent_gt_seven.R1.H1
-- Credit: @DiscoCharlie

open ThabitNumber

namespace OMA.P_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1_H1

private lemma five_dvd_thabit_of_mod_four {k : ℕ} (hk : k % 4 = 1) :
    5 ∣ 3 * 2 ^ k - 1 := by
  have hpow : 2 ^ k ≡ 2 [MOD 5] := by
    have hk' : k = 4 * (k / 4) + 1 := by omega
    rw [hk', pow_add, pow_mul, pow_one]
    have h16 : (2 ^ 4 : ℕ) ≡ 1 [MOD 5] := by decide
    simpa using (h16.pow (k / 4)).mul_right 2
  have hmul : 3 * 2 ^ k ≡ 1 [MOD 5] := by
    have h1 : 3 * 2 ^ k ≡ 3 * 2 [MOD 5] := hpow.mul_left 3
    have h2 : 3 * 2 ≡ 1 [MOD 5] := by decide
    exact h1.trans h2
  have hge : 1 ≤ 3 * 2 ^ k := by
    have := Nat.one_le_pow k 2 (by norm_num)
    omega
  exact (Nat.modEq_iff_dvd' hge).mp hmul.symm

private lemma seven_dvd_r_of_three_dvd {n : ℕ} (hn : 1 ≤ n) (h3 : n % 3 = 0) :
    7 ∣ 9 * 2 ^ (2 * n - 1) - 1 := by
  have hpow : 2 ^ (2 * n - 1) ≡ 4 [MOD 7] := by
    have hq : 2 * n - 1 = 3 * (2 * (n / 3) - 1) + 2 := by omega
    rw [hq, pow_add, pow_mul]
    have h8 : (2 ^ 3 : ℕ) ≡ 1 [MOD 7] := by decide
    simpa using (h8.pow (2 * (n / 3) - 1)).mul_right 4
  have hmul : 9 * 2 ^ (2 * n - 1) ≡ 1 [MOD 7] := by
    have h1 : 9 * 2 ^ (2 * n - 1) ≡ 9 * 4 [MOD 7] := hpow.mul_left 9
    have h2 : 9 * 4 ≡ 1 [MOD 7] := by decide
    exact h1.trans h2
  have hge : 1 ≤ 9 * 2 ^ (2 * n - 1) := by
    have := Nat.one_le_pow (2 * n - 1) 2 (by norm_num)
    omega
  exact (Nat.modEq_iff_dvd' hge).mp hmul.symm

private lemma thirteen_dvd_thabit_of_mod_twelve {n : ℕ} (h12 : n % 12 = 8) :
    13 ∣ 3 * 2 ^ n - 1 := by
  have hpow : 2 ^ n ≡ 256 [MOD 13] := by
    have hn : n = 12 * (n / 12) + 8 := by omega
    rw [hn, pow_add, pow_mul, show (2 ^ 8 : ℕ) = 256 by norm_num]
    have h4096 : (2 ^ 12 : ℕ) ≡ 1 [MOD 13] := by decide
    have hmul := (h4096.pow (n / 12)).mul_right 256
    simpa only [one_pow, one_mul] using hmul
  have hmul : 3 * 2 ^ n ≡ 1 [MOD 13] := by
    have h1 : 3 * 2 ^ n ≡ 3 * 256 [MOD 13] := hpow.mul_left 3
    have h2 : 3 * 256 ≡ 1 [MOD 13] := by decide
    exact h1.trans h2
  have hge : 1 ≤ 3 * 2 ^ n := by
    have := Nat.one_le_pow n 2 (by norm_num)
    omega
  exact (Nat.modEq_iff_dvd' hge).mp hmul.symm

theorem proof : OMA.R_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1.H1 := by
  constructor
  · rintro ⟨n, hn, hp1, hp2, hpr⟩
    have hp1' : (3 * 2 ^ (n - 1) - 1).Prime := hp1
    have hp2' : (3 * 2 ^ n - 1).Prime := hp2
    have h2_7 : 128 ≤ 2 ^ (n - 1) := by
      have : 7 ≤ n - 1 := by omega
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) this
    have h2_8 : 256 ≤ 2 ^ n := by
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmod4_ne1 : n % 4 ≠ 1 := by
      intro h1
      have hdvd := five_dvd_thabit_of_mod_four h1
      rcases (Nat.dvd_prime hp2').mp hdvd with h | h <;> omega
    have hmod4_ne2 : n % 4 ≠ 2 := by
      intro h2
      have hdvd := five_dvd_thabit_of_mod_four (k := n - 1) (by omega)
      rcases (Nat.dvd_prime hp1').mp hdvd with h | h <;> omega
    have hmod3_ne0 : n % 3 ≠ 0 := by
      intro h0
      have hdvd := seven_dvd_r_of_three_dvd (by omega) h0
      have h2_15 : 32768 ≤ 2 ^ (2 * n - 1) := by
        calc 32768 = 2 ^ 15 := by norm_num
          _ ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases (Nat.dvd_prime hpr).mp hdvd with h | h <;> omega
    have hmod12_ne8 : n % 12 ≠ 8 := by
      intro h8
      have hdvd := thirteen_dvd_thabit_of_mod_twelve h8
      rcases (Nat.dvd_prime hp2').mp hdvd with h | h <;> omega
    have hmod12 : n % 12 = 4 ∨ n % 12 = 7 ∨ n % 12 = 11 := by omega
    have hne11 : n ≠ 11 := by
      rintro rfl
      have hdvd : 37 ∣ 3 * 2 ^ (11 - 1) - 1 := by decide
      rcases (Nat.dvd_prime hp1').mp hdvd with h1 | h2 <;> omega
    have hge16 : 16 ≤ n := by omega
    exact ⟨n, hge16, hmod12, hp1', hp2', hpr⟩
  · rintro ⟨n, hge16, _, hp1, hp2, hpr⟩
    exact ⟨n, by omega, hp1, hp2, hpr⟩

end OMA.P_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1_H1

theorem OMA.solution : OMA.R_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1.H1 :=
  OMA.P_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1_H1.proof
