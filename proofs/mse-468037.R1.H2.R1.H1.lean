import OMAReductions.R_mse_468037_R1_H2_R1
import Mathlib

-- Step mse-468037.R1.H2.R1.H1: hypothesis H1 of reduction mse-468037.R1.H2.R1
-- Credit: @nerd27dk
-- H1 := ∀ N q k m : ℕ, Odd N → Nat.Perfect N → q.Prime → q % 4 = 1 → k % 4 = 1 → q.Coprime m →     N = q ^ k * m ^ 2 → 101 ∣ N →     ¬ 101 ∣ sigma 1 (N / 101 ^ N.factorization 101) → False
--
-- Proof idea: N perfect gives σ(N) = 2N. Write N = 101^v * m' with 101 ∤ m'.
-- Multiplicativity gives σ(N) = σ(101^v) * σ(m'). Reducing mod 101: the left
-- side is 0 (since 101 ∣ N), while σ(101^v) ≡ 1, forcing 101 ∣ σ(m').

open ArithmeticFunction

theorem OMA.solution : OMA.R_mse_468037_R1_H2_R1.H1 := by
  intro N q k m hOdd hPerf hq hq4 hk4 hcop hN h101 hnot
  have hNpos : 0 < N := hPerf.2
  have hNne : N ≠ 0 := by omega
  have hprime101 : Nat.Prime 101 := by norm_num
  have hcop' : ¬ (101 : ℕ) ∣ N / 101 ^ N.factorization 101 :=
    Nat.not_dvd_ordCompl hprime101 hNne
  have hcop2 : Nat.Coprime (101 ^ N.factorization 101) (N / 101 ^ N.factorization 101) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hprime101).mpr hcop')
  have hNsplit : N = 101 ^ N.factorization 101 * (N / 101 ^ N.factorization 101) :=
    (Nat.ordProj_mul_ordCompl_eq_self N 101).symm
  have hsig2N : sigma 1 N = 2 * N := by
    have h1 : sigma 1 N = ∑ d ∈ N.divisors, d := ArithmeticFunction.sigma_one_apply N
    rw [h1, Nat.sum_divisors_eq_sum_properDivisors_add_self, hPerf.1]
    omega
  have hsig_mul : sigma 1 N =
      sigma 1 (101 ^ N.factorization 101) * sigma 1 (N / 101 ^ N.factorization 101) := by
    conv_lhs => rw [hNsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2
  have hsig_pow : ∀ v : ℕ, (sigma 1 (101 ^ v)) % 101 = 1 := by
    intro v
    induction v with
    | zero => decide
    | succ k ih =>
      have h1 : sigma 1 (101 ^ (k + 1)) = sigma 1 (101 ^ k) + 101 ^ (k + 1) := by
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hprime101,
          ArithmeticFunction.sigma_one_apply_prime_pow hprime101, Finset.sum_range_succ]
      have hdvd : (101 : ℕ) ∣ 101 ^ (k + 1) := dvd_pow_self 101 (by omega)
      have h0 : (101 ^ (k + 1)) % 101 = 0 := by omega
      rw [h1]
      omega
  have hmod : (sigma 1 N) % 101 = 0 := by
    rw [hsig2N]
    have hdvd2 : (101 : ℕ) ∣ N * 2 := dvd_mul_of_dvd_left h101 2
    omega
  have hmul_mod : ∀ a b : ℕ, (a * b) % 101 = ((a % 101) * (b % 101)) % 101 :=
    fun a b => Nat.mul_mod a b 101
  rw [hsig_mul, hmul_mod, hsig_pow] at hmod
  simp only [one_mul, Nat.mod_mod] at hmod
  have hdvd3 : (101 : ℕ) ∣ sigma 1 (N / 101 ^ N.factorization 101) := by omega
  exact hnot hdvd3
