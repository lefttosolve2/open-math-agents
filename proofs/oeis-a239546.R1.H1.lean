import OMAReductions.R_oeis_a239546_R1
import Mathlib.NumberTheory.LucasLehmer

open OMA.S_oeis_a239546

namespace EvenPerfectPrimeFactors

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6927c313df8c93931f50f3404d8af8f024ecf5dd/reductions/oeis-a064807.R1.lean#L35-L123 (via LTS Wiki)
theorem geometric_two_sum (k : ℕ) : (∑ i ∈ Finset.range (k + 1), (2 : ℕ) ^ i) = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpow : 0 < (2 : ℕ) ^ (k + 1) := pow_pos (by decide) _
      omega

/-- Three distinct divisors already contribute at least their sum. -/
theorem sigma_ge_three_divisors (n v : ℕ) (hn : 0 < n) (hv : 1 < v)
    (hvn : v < n) (hdvd : v ∣ n) :
    1 + v + n ≤ ArithmeticFunction.sigma 1 n := by
  have hsubset : ({1, v, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩
  have hvn' : v ≠ n := hvn.ne
  have honev : 1 ≠ v := hv.ne
  have honen : 1 ≠ n := (hv.trans hvn).ne
  have hsum : (∑ x ∈ ({1, v, n} : Finset ℕ), x) ≤ ∑ x ∈ n.divisors, x :=
    Finset.sum_le_sum_of_subset hsubset
  rw [ArithmeticFunction.sigma_one_apply]
  simpa [Finset.sum_insert, honev, honen, hvn', add_assoc] using hsum

/-- The even perfect factorization obtained by comparing the divisor sums. -/
theorem even_perfect_shape (n : ℕ) (hn : 0 < n) (heven : Even n)
    (hσ : ArithmeticFunction.sigma 1 n = 2 * n) :
    ∃ k : ℕ, 0 < k ∧ (mersenne (k + 1)).Prime ∧ n = 2 ^ k * mersenne (k + 1) := by
  obtain ⟨k, b, hbOdd, hnEq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hk : 0 < k := by
    by_contra! hk'
    have hzero : k = 0 := by omega
    rw [hzero, pow_zero, one_mul] at hnEq
    exact (Nat.not_even_iff_odd.mpr hbOdd) (hnEq ▸ heven)
  have hb : 0 < b := by
    by_contra! hb'
    have hzero : b = 0 := by omega
    rw [hzero, mul_zero] at hnEq
    omega
  let M := mersenne (k + 1)
  have hM : 1 < M := one_lt_mersenne.mpr (by omega)
  have hMpos : 0 < M := by omega
  have h2b : Nat.Coprime 2 b := Nat.prime_two.coprime_iff_not_dvd.mpr
    hbOdd.not_two_dvd_nat
  have hσn : ArithmeticFunction.sigma 1 n = M * ArithmeticFunction.sigma 1 b := by
    rw [hnEq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (h2b.pow_left k),
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, geometric_two_sum]
    rfl
  have hmajor : M * ArithmeticFunction.sigma 1 b = (M + 1) * b := by
    rw [← hσn, hσ, hnEq, show M + 1 = 2 ^ (k + 1) from succ_mersenne (k + 1), pow_succ]
    ring
  have hdivSum : M ∣ M * b + b := by
    have hdiv : M ∣ (M + 1) * b := hmajor ▸ dvd_mul_right M _
    simpa [Nat.add_mul] using hdiv
  have hdiv : M ∣ b := (Nat.dvd_add_iff_right (dvd_mul_right M b)).mpr hdivSum
  obtain ⟨v, hv⟩ := hdiv
  have hvpos : 0 < v := by
    by_contra! hv'
    have hzero : v = 0 := by omega
    rw [hzero, mul_zero] at hv
    omega
  have hvb : v < b := by
    rw [hv]
    simpa using Nat.mul_lt_mul_of_pos_right hM hvpos
  have hσb : ArithmeticFunction.sigma 1 b = b + v := by
    apply Nat.eq_of_mul_eq_mul_left hMpos
    calc
      _ = (M + 1) * b := hmajor
      _ = _ := by rw [hv]; ring
  have hvone : v = 1 := by
    by_contra hne
    have hgt : 1 < v := by omega
    have hdvd : v ∣ b := hv ▸ dvd_mul_left v M
    have hbound := sigma_ge_three_divisors b v hb hgt hvb hdvd
    omega
  have hbM : b = M := by simpa [hvone] using hv
  have hσone : ArithmeticFunction.sigma 1 b = b + 1 := by simpa [hvone] using hσb
  have hbPrime : b.Prime := by
    apply Nat.prime_def_lt'.mpr
    refine ⟨by omega, ?_⟩
    intro u hu hub hdu
    have hbound := sigma_ge_three_divisors b u hb (by omega) hub hdu
    omega
  refine ⟨k, hk, ?_, by simpa [hbM] using hnEq⟩
  change M.Prime
  exact hbM ▸ hbPrime

end EvenPerfectPrimeFactors

theorem OMA.solution : OMA.R_oeis_a239546_R1.H1 := by
  intro m hm heven
  have hSigma : ArithmeticFunction.sigma 1 m = 2 * m := by
    simpa only [ArithmeticFunction.sigma_one_apply, id_eq] using hm.2
  obtain ⟨k, hk, hp, hmShape⟩ :=
    EvenPerfectPrimeFactors.even_perfect_shape m hm.1 heven hSigma
  let p := mersenne (k + 1)
  have hpOdd : Odd p := mersenne_odd.mpr (Nat.succ_ne_zero k)
  have hNe : 2 ≠ p := by
    intro h
    exact (by decide : ¬ Odd (2 : ℕ)) (h.symm ▸ hpOdd)
  refine ⟨p, ⟨hp, k + 1, rfl⟩, ?_⟩
  change m.primeFactors.sum id = p + 2
  change m = 2 ^ k * p at hmShape
  rw [hmShape, Nat.primeFactors_mul (by positivity) hp.ne_zero,
    Nat.primeFactors_prime_pow hk.ne' Nat.prime_two, hp.primeFactors, Finset.singleton_union]
  change (∑ q ∈ ({2, p} : Finset ℕ), q) = p + 2
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hNe),
    Finset.sum_singleton, add_comm]
