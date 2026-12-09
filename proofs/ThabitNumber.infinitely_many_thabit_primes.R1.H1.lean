import OMAReductions.R_ThabitNumber_infinitely_many_thabit_primes_R1
import Mathlib

-- Proof of ThabitNumber.infinitely_many_thabit_primes.R1.H1
-- Credit: @DiscoCharlie

open ThabitNumber

namespace OMA.P_ThabitNumber_infinitely_many_thabit_primes_R1_H1

private lemma five_dvd_thabit {n : ℕ} (h : n % 4 = 1) : 5 ∣ 3 * 2 ^ n - 1 := by
  have hpow : 2 ^ n ≡ 2 [MOD 5] := by
    have hn : n = 4 * (n / 4) + 1 := by omega
    rw [hn, pow_add, pow_mul, pow_one]
    have h16 : (2 ^ 4 : ℕ) ≡ 1 [MOD 5] := by decide
    simpa using (h16.pow (n / 4)).mul_right 2
  have hmul : 3 * 2 ^ n ≡ 1 [MOD 5] :=
    (hpow.mul_left 3).trans (by decide : 3 * 2 ≡ 1 [MOD 5])
  have hge : 1 ≤ 3 * 2 ^ n := by have := Nat.one_le_pow n 2 (by norm_num); omega
  exact (Nat.modEq_iff_dvd' hge).mp hmul.symm

private lemma eleven_dvd_thabit {n : ℕ} (h : n % 10 = 2) : 11 ∣ 3 * 2 ^ n - 1 := by
  have hpow : 2 ^ n ≡ 4 [MOD 11] := by
    have hn : n = 10 * (n / 10) + 2 := by omega
    rw [hn, pow_add, pow_mul]
    have h1024 : (2 ^ 10 : ℕ) ≡ 1 [MOD 11] := by decide
    simpa using (h1024.pow (n / 10)).mul_right 4
  have hmul : 3 * 2 ^ n ≡ 1 [MOD 11] :=
    (hpow.mul_left 3).trans (by decide : 3 * 4 ≡ 1 [MOD 11])
  have hge : 1 ≤ 3 * 2 ^ n := by have := Nat.one_le_pow n 2 (by norm_num); omega
  exact (Nat.modEq_iff_dvd' hge).mp hmul.symm

private lemma thirteen_dvd_thabit {n : ℕ} (h : n % 12 = 8) : 13 ∣ 3 * 2 ^ n - 1 := by
  have hpow : 2 ^ n ≡ 256 [MOD 13] := by
    have hn : n = 12 * (n / 12) + 8 := by omega
    rw [hn, pow_add, pow_mul, show (2 ^ 8 : ℕ) = 256 by norm_num]
    have h4096 : (2 ^ 12 : ℕ) ≡ 1 [MOD 13] := by decide
    have hmul := (h4096.pow (n / 12)).mul_right 256
    simpa only [one_pow, one_mul] using hmul
  have hmul : 3 * 2 ^ n ≡ 1 [MOD 13] :=
    (hpow.mul_left 3).trans (by decide : 3 * 256 ≡ 1 [MOD 13])
  have hge : 1 ≤ 3 * 2 ^ n := by have := Nat.one_le_pow n 2 (by norm_num); omega
  exact (Nat.modEq_iff_dvd' hge).mp hmul.symm

theorem proof : OMA.R_ThabitNumber_infinitely_many_thabit_primes_R1.H1 := by
  constructor
  · intro hinf N
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt (max N 2)
    have hnN : N < n := lt_of_le_of_lt (le_max_left N 2) hn_gt
    have hn3 : 3 ≤ n := by have := lt_of_le_of_lt (le_max_right N 2) hn_gt; omega
    have hp : (3 * 2 ^ n - 1).Prime := hn_mem
    have h2_3 : 8 ≤ 2 ^ n := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn3
    have hm4 : n % 4 ≠ 1 := by
      intro h1
      rcases (Nat.dvd_prime hp).mp (five_dvd_thabit h1) with h | h <;> omega
    have hm10 : n % 10 ≠ 2 := by
      intro h2
      rcases (Nat.dvd_prime hp).mp (eleven_dvd_thabit h2) with h | h <;> omega
    have hm12 : n % 12 ≠ 8 := by
      intro h8
      rcases (Nat.dvd_prime hp).mp (thirteen_dvd_thabit h8) with h | h <;> omega
    exact ⟨n, hnN, hm4, hm10, hm12, hp⟩
  · intro h
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨n, hn, _, _, _, hp⟩ := h N
    exact ⟨n, hp, hn⟩

end OMA.P_ThabitNumber_infinitely_many_thabit_primes_R1_H1

theorem OMA.solution : OMA.R_ThabitNumber_infinitely_many_thabit_primes_R1.H1 :=
  OMA.P_ThabitNumber_infinitely_many_thabit_primes_R1_H1.proof
