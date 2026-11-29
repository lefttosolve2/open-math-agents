import OMAStatements.S_mo_343671
import Mathlib

namespace OMA.P343671

open OMA.S_mo_343671 Finset

theorem sig_pow (i : ℕ) : ArithmeticFunction.sigma 1 (2 ^ i) = ∑ j ∈ range (i + 1), 2 ^ j :=
  ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two

theorem sig_mul (a k : ℕ) (hk : Odd k) :
    ArithmeticFunction.sigma 1 (2 ^ a * k) =
      ArithmeticFunction.sigma 1 (2 ^ a) * ArithmeticFunction.sigma 1 k := by
  apply ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
  have : ¬ 2 ∣ k := by
    rcases hk with ⟨t, rfl⟩
    omega
  exact (Nat.prime_two.coprime_iff_not_dvd.2 this).pow_left a

theorem key (m : ℕ) : (ArithmeticFunction.sigma 1 (2 * m) : ℤ) =
    3 * (ArithmeticFunction.sigma 1 m : ℤ) -
      (if 2 ∣ m then 2 * (ArithmeticFunction.sigma 1 (m / 2) : ℤ) else 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨a, k, hk, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hk2 : ¬ 2 ∣ k := by
    rcases hk with ⟨t, rfl⟩
    omega
  rcases a with _ | b
  · simp only [pow_zero, one_mul]
    have h2 : 2 * k = 2 ^ 1 * k := by ring
    rw [if_neg hk2, h2, sig_mul 1 k hk, sig_pow]
    push_cast
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  · have e1 : 2 * (2 ^ (b + 1) * k) = 2 ^ (b + 2) * k := by ring
    have e2 : 2 ^ (b + 1) * k / 2 = 2 ^ b * k := by
      rw [show 2 ^ (b + 1) * k = (2 ^ b * k) * 2 by ring]
      exact Nat.mul_div_cancel _ (by norm_num)
    have hd : 2 ∣ 2 ^ (b + 1) * k := ⟨2 ^ b * k, by ring⟩
    rw [if_pos hd, e1, e2, sig_mul _ k hk, sig_mul _ k hk, sig_mul _ k hk, sig_pow, sig_pow,
      sig_pow]
    push_cast
    simp only [Finset.sum_range_succ]
    ring

theorem main_nat (N : ℕ) :
    ∑ n ∈ Icc 1 N, (-1 : ℤ) ^ n * (ArithmeticFunction.sigma 1 n : ℤ) =
      -(∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n : ℤ)) +
        6 * ∑ n ∈ Icc 1 (N / 2), (ArithmeticFunction.sigma 1 n : ℤ) -
          4 * ∑ n ∈ Icc 1 (N / 4), (ArithmeticFunction.sigma 1 n : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega), ih]
    have hmod : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · rw [show (N + 1) / 2 = N / 2 by omega, show (N + 1) / 4 = N / 4 by omega]
      have ho : Odd (N + 1) := ⟨N / 2, by omega⟩
      rw [ho.neg_one_pow]
      ring
    · rw [show (N + 1) / 2 = N / 2 + 1 by omega, show (N + 1) / 4 = N / 4 by omega,
        Finset.sum_Icc_succ_top (show 1 ≤ N / 2 + 1 by omega)]
      have he : Even (N + 1) := ⟨(N + 1) / 2, by omega⟩
      rw [he.neg_one_pow]
      have hk := key (N / 2 + 1)
      rw [if_neg (by omega), show 2 * (N / 2 + 1) = N + 1 by omega] at hk
      rw [hk]
      ring
    · rw [show (N + 1) / 2 = N / 2 by omega, show (N + 1) / 4 = N / 4 by omega]
      have ho : Odd (N + 1) := ⟨N / 2, by omega⟩
      rw [ho.neg_one_pow]
      ring
    · rw [show (N + 1) / 2 = N / 2 + 1 by omega, show (N + 1) / 4 = N / 4 + 1 by omega,
        Finset.sum_Icc_succ_top (show 1 ≤ N / 2 + 1 by omega),
        Finset.sum_Icc_succ_top (show 1 ≤ N / 4 + 1 by omega)]
      have he : Even (N + 1) := ⟨(N + 1) / 2, by omega⟩
      rw [he.neg_one_pow]
      have hk := key (N / 2 + 1)
      rw [if_pos (by omega), show 2 * (N / 2 + 1) = N + 1 by omega,
        show (N / 2 + 1) / 2 = N / 4 + 1 by omega] at hk
      rw [hk]
      ring

end OMA.P343671

open OMA.S_mo_343671 in
theorem OMA.solution : type_of% @OMA.S_mo_343671.main := by
  intro x
  have h2 : ⌊2 * x⌋₊ = ⌊4 * x⌋₊ / 2 := by
    rw [← Nat.floor_div_natCast]
    congr 1
    push_cast
    ring
  have h1 : ⌊x⌋₊ = ⌊4 * x⌋₊ / 4 := by
    rw [← Nat.floor_div_natCast]
    congr 1
    push_cast
    ring
  simp only [A, S]
  rw [h2, h1]
  exact OMA.P343671.main_nat _
