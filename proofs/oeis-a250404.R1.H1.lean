import OMAReductions.R_oeis_a250404_R1
import Mathlib

-- Step oeis-a250404.R1.H1: hypothesis H1 of reduction oeis-a250404.R1
-- Credit: @brunopjacob
-- H1 := 4294967295 ∈ {k : ℕ | IsTerm k}

/-! `4294967295 = 3 * 5 * 17 * 257 * 65537` is the product of the five known Fermat primes
`2 ^ (2 ^ i) + 1`, `i < 5`. A divisor is a product of a subset of them, and its totient is
`2 ^ j` where `j` is the number whose binary digits mark the subset. So the totients of the
divisors are exactly `2 ^ j` for `j < 32`, the proper divisors of `2 ^ 32`.

One inclusion needs no list of divisors: the totient of a divisor divides the totient of the
number, which is `2 ^ 31`. -/

namespace A250404H1

/-- Totient of a product of powers (exponent at most one) of the five Fermat primes. -/
lemma totient_fermat (b0 b1 b2 b3 b4 : ℕ) (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1)
    (h4 : b4 ≤ 1) :
    Nat.totient (3 ^ b0 * 5 ^ b1 * 17 ^ b2 * 257 ^ b3 * 65537 ^ b4) =
      2 ^ (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4) := by
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p257 : Nat.Prime 257 := by norm_num
  have p65537 : Nat.Prime 65537 := by norm_num
  have t0 : Nat.totient (3 ^ b0) = 2 ^ b0 := by
    interval_cases b0
    · simp
    · norm_num [Nat.totient_prime p3]
  have t1 : Nat.totient (5 ^ b1) = 2 ^ (2 * b1) := by
    interval_cases b1
    · simp
    · norm_num [Nat.totient_prime p5]
  have t2 : Nat.totient (17 ^ b2) = 2 ^ (4 * b2) := by
    interval_cases b2
    · simp
    · norm_num [Nat.totient_prime p17]
  have t3 : Nat.totient (257 ^ b3) = 2 ^ (8 * b3) := by
    interval_cases b3
    · simp
    · norm_num [Nat.totient_prime p257]
  have t4 : Nat.totient (65537 ^ b4) = 2 ^ (16 * b4) := by
    interval_cases b4
    · simp
    · norm_num [Nat.totient_prime p65537]
  have c01 : Nat.Coprime (3 ^ b0) (5 ^ b1) := Nat.Coprime.pow _ _ (by norm_num)
  have c02 : Nat.Coprime (3 ^ b0) (17 ^ b2) := Nat.Coprime.pow _ _ (by norm_num)
  have c03 : Nat.Coprime (3 ^ b0) (257 ^ b3) := Nat.Coprime.pow _ _ (by norm_num)
  have c04 : Nat.Coprime (3 ^ b0) (65537 ^ b4) := Nat.Coprime.pow _ _ (by norm_num)
  have c12 : Nat.Coprime (5 ^ b1) (17 ^ b2) := Nat.Coprime.pow _ _ (by norm_num)
  have c13 : Nat.Coprime (5 ^ b1) (257 ^ b3) := Nat.Coprime.pow _ _ (by norm_num)
  have c14 : Nat.Coprime (5 ^ b1) (65537 ^ b4) := Nat.Coprime.pow _ _ (by norm_num)
  have c23 : Nat.Coprime (17 ^ b2) (257 ^ b3) := Nat.Coprime.pow _ _ (by norm_num)
  have c24 : Nat.Coprime (17 ^ b2) (65537 ^ b4) := Nat.Coprime.pow _ _ (by norm_num)
  have c34 : Nat.Coprime (257 ^ b3) (65537 ^ b4) := Nat.Coprime.pow _ _ (by norm_num)
  have d2 : Nat.Coprime (3 ^ b0 * 5 ^ b1) (17 ^ b2) := Nat.coprime_mul_iff_left.mpr ⟨c02, c12⟩
  have d3 : Nat.Coprime (3 ^ b0 * 5 ^ b1 * 17 ^ b2) (257 ^ b3) :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨c03, c13⟩, c23⟩
  have d4 : Nat.Coprime (3 ^ b0 * 5 ^ b1 * 17 ^ b2 * 257 ^ b3) (65537 ^ b4) :=
    Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨c04, c14⟩, c24⟩, c34⟩
  rw [Nat.totient_mul d4, Nat.totient_mul d3, Nat.totient_mul d2, Nat.totient_mul c01,
    t0, t1, t2, t3, t4, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

lemma totient_all : Nat.totient 4294967295 = 2 ^ 31 := by
  have h := totient_fermat 1 1 1 1 1 le_rfl le_rfl le_rfl le_rfl le_rfl
  norm_num at h
  rw [h]; norm_num

end A250404H1

theorem OMA.solution : OMA.R_oeis_a250404_R1.H1 := by
  show OMA.S_oeis_a250404.IsTerm 4294967295
  refine ⟨by norm_num, ?_⟩
  have e : (4294967295 : ℕ) + 1 = 2 ^ 32 := by norm_num
  rw [e]
  ext x
  rw [Finset.mem_image, Nat.mem_properDivisors]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hdvd : Nat.totient d ∣ 2 ^ 31 := by
      rw [← A250404H1.totient_all]
      exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
    refine ⟨hdvd.trans ⟨2, by norm_num⟩, ?_⟩
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  · rintro ⟨hx, hlt⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
    have hj32 : j < 32 := by
      rcases Nat.lt_or_ge j 32 with h | h
      · exact h
      · have : j = 32 := le_antisymm hj h
        subst this
        exact absurd hlt (lt_irrefl _)
    refine ⟨3 ^ (j % 2) * 5 ^ (j / 2 % 2) * 17 ^ (j / 4 % 2) * 257 ^ (j / 8 % 2)
      * 65537 ^ (j / 16 % 2), ?_, ?_⟩
    · rw [Nat.mem_divisors]
      refine ⟨?_, by norm_num⟩
      have key : (4294967295 : ℕ) = 3 ^ 1 * 5 ^ 1 * 17 ^ 1 * 257 ^ 1 * 65537 ^ 1 := by norm_num
      rw [key]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega)))
        (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))
    · rw [A250404H1.totient_fermat _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      congr 1
      omega
