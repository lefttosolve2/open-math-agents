import OMAStatements.S_oeis_a065764
import Mathlib

-- Reduction oeis-a065764.R1 of A065764: Sum of divisors of square numbers.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` reduces the claim to two cases of Goormaghtigh's equation with odd lengths:
* if `sigma(a^2)` is prime then `a` is a power `q^e` of a prime with `e ≥ 1`
  (`prime_pow_of_sigma_sq`): otherwise `a = q^e * n` with `q ∤ n`, `n > 1`, and `sigma(a^2)` is the
  product `sigma(q^(2e)) * sigma(n^2)` of two numbers larger than 1;
* then `sigma(a^2) = 1 + q + ⋯ + q^(2e)` is a repunit of odd length `2e + 1 ≥ 3` in base `q`, so a
  prime `p = sigma(a^2) = sigma(b^2)` with `a ≠ b` gives two such repunits. Equal bases force equal
  lengths (`repunit_lt`), hence `a = b`. For distinct bases:
  - if one length is 3, `H1` (Yuan, J. Number Theory 112 (2005) 20–25: the equation
    `(x^3 - 1)/(x - 1) = (y^n - 1)/(y - 1)` with `n` odd and `x ≠ y` has only the solutions
    `(5, 2, 5)` and `(90, 2, 13)`) leaves `31 = 1 + 5 + 25 = 1 + 2 + 4 + 8 + 16`, since 90 is not
    prime;
  - if both lengths are at least 5, `H2` (the open part of Goormaghtigh's conjecture: no two
    repunits of lengths at least 4 in distinct bases coincide) rules the case out.
`31 = sigma(16) = sigma(25)` is checked directly.
-/

namespace OMA.R_oeis_a065764_R1

open Finset

/-- Yuan (2005): Goormaghtigh's equation with a three-digit repunit and an odd length. -/
def H1 : Prop := ∀ x y n : ℕ, 1 < x → 1 < y → x ≠ y → Odd n → 3 ≤ n →
    ∑ i ∈ range 3, x ^ i = ∑ i ∈ range n, y ^ i →
    (x = 5 ∧ y = 2 ∧ n = 5) ∨ (x = 90 ∧ y = 2 ∧ n = 13)

/-- The open case used here: repunits in two distinct prime bases with odd lengths at least 5
never coincide. -/
def H2 : Prop := ∀ q r e f : ℕ, q.Prime → r.Prime → q ≠ r → 2 ≤ e → 2 ≤ f →
    ∑ i ∈ range (2 * e + 1), q ^ i ≠ ∑ i ∈ range (2 * f + 1), r ^ i

theorem le_sigma {x : ℕ} (hx : x ≠ 0) : x ≤ ArithmeticFunction.sigma 1 x := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le i) (Nat.mem_divisors_self x hx)

/-- If `sigma(a^2)` is prime, `a` is a positive power of a prime. -/
theorem prime_pow_of_sigma_sq {a : ℕ} (ha : 0 < a)
    (hp : (ArithmeticFunction.sigma 1 (a ^ 2)).Prime) :
    ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ a = q ^ e := by
  have ha1 : a ≠ 1 := by
    rintro rfl
    rw [one_pow, ArithmeticFunction.sigma_one] at hp
    exact Nat.not_prime_one hp
  obtain ⟨q, hqdef⟩ : ∃ q, q = a.minFac := ⟨_, rfl⟩
  have hqp : q.Prime := by
    rw [hqdef]
    exact Nat.minFac_prime ha1
  have hqa : q ∣ a := by
    rw [hqdef]
    exact Nat.minFac_dvd a
  obtain ⟨e, n, hnd, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' q hqp.ne_one
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, pow_zero, one_mul] at hn
      rw [hn] at hqa
      exact absurd hqa hnd
    · exact h
  by_cases hn1 : n = 1
  · exact ⟨q, e, hqp, he, by rw [hn, hn1, mul_one]⟩
  · exfalso
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hn
      omega
    have hcop : Nat.Coprime ((q ^ e) ^ 2) (n ^ 2) :=
      Nat.Coprime.pow 2 2 (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hqp).mpr hnd))
    have hmul : ArithmeticFunction.sigma 1 (a ^ 2) =
        ArithmeticFunction.sigma 1 ((q ^ e) ^ 2) * ArithmeticFunction.sigma 1 (n ^ 2) := by
      rw [hn, mul_pow]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hmul] at hp
    have hq2 : 2 ≤ q ^ e :=
      le_trans hqp.two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he) _)
    have hn2 : 2 ≤ n := by omega
    have h1 : 4 ≤ ArithmeticFunction.sigma 1 ((q ^ e) ^ 2) := by
      have := le_sigma (x := (q ^ e) ^ 2) (by positivity)
      nlinarith
    have h2 : 4 ≤ ArithmeticFunction.sigma 1 (n ^ 2) := by
      have := le_sigma (x := n ^ 2) (by positivity)
      nlinarith
    exact Nat.not_prime_mul (by omega) (by omega) hp

/-- In a base at least 2, a longer repunit is larger. -/
theorem repunit_lt {q m n : ℕ} (hq : 0 < q) (h : m < n) :
    ∑ i ∈ range m, q ^ i < ∑ i ∈ range n, q ^ i :=
  Finset.sum_lt_sum_of_subset (Finset.range_subset_range.mpr h.le)
    (Finset.mem_range.mpr h) (by simp) (by positivity) (fun j _ _ => Nat.zero_le _)

theorem sigma_sq_prime_pow {q e : ℕ} (hq : q.Prime) :
    ArithmeticFunction.sigma 1 ((q ^ e) ^ 2) = ∑ i ∈ range (2 * e + 1), q ^ i := by
  rw [← pow_mul, ArithmeticFunction.sigma_one_apply_prime_pow hq, mul_comm e 2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065764.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, a, b, ha, hb, hab, hpa, hpb⟩
    obtain ⟨q, e, hq, he, rfl⟩ := prime_pow_of_sigma_sq ha (hpa ▸ hp)
    obtain ⟨r, f, hr, hf, rfl⟩ := prime_pow_of_sigma_sq hb (hpb ▸ hp)
    rw [sigma_sq_prime_pow hq] at hpa
    rw [sigma_sq_prime_pow hr] at hpb
    have hS : ∑ i ∈ range (2 * e + 1), q ^ i = ∑ i ∈ range (2 * f + 1), r ^ i := by
      rw [hpa, hpb]
    by_cases hqr : q = r
    · subst hqr
      exfalso
      rcases Nat.lt_trichotomy e f with h | h | h
      · have := repunit_lt (q := q) hq.pos (show 2 * e + 1 < 2 * f + 1 by omega)
        omega
      · exact hab (by rw [h])
      · have := repunit_lt (q := q) hq.pos (show 2 * f + 1 < 2 * e + 1 by omega)
        omega
    · by_cases he1 : e = 1
      · subst he1
        rcases h1 q r (2 * f + 1) hq.one_lt hr.one_lt hqr ⟨f, rfl⟩ (by omega) hS with
          ⟨rfl, rfl, _⟩ | ⟨rfl, _, _⟩
        · rw [← hpa]
          decide
        · exact absurd hq (by norm_num)
      · by_cases hf1 : f = 1
        · subst hf1
          rcases h1 r q (2 * e + 1) hr.one_lt hq.one_lt (Ne.symm hqr) ⟨e, rfl⟩ (by omega)
            hS.symm with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _⟩
          · rw [← hpb]
            decide
          · exact absurd hr (by norm_num)
        · exact absurd hS (h2 q r e f hq hr hqr (by omega) (by omega))
  · rintro rfl
    refine ⟨by norm_num, 4, 5, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, sigma_sq_prime_pow Nat.prime_two]
      decide
    · rw [show ((5 : ℕ) ^ 2) = (5 ^ 1) ^ 2 by norm_num, sigma_sq_prime_pow (by norm_num)]
      decide

end OMA.R_oeis_a065764_R1
