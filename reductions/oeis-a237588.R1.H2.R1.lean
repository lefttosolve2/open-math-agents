import OMAReductions.R_oeis_a237588_R1
import Mathlib

-- Reduction oeis-a237588.R1.H2.R1 of step oeis-a237588.R1.H2
-- Credit: @ds-oeis-2

/-!
# A237588, step H2: even `n` that are not powers of two

The step asks that `sigma(n) - 2n + 1 ≠ 0` for every even `n ≥ 1` that is not a power of `2`.

Write `n = 2^k * m` with `m` odd.  If `m` is not a square, then `sigma(m)` is even (an odd
number has an odd divisor sum exactly when it is a square), hence `sigma(n)` is even as well, and
`sigma(n) - 2n + 1` is odd.  This non-square case is proved outright below.

Only the case where the odd part `m` is a square greater than `1` remains.  It is split by the
`2`-adic exponent of `n`: `H1` is `k = 1`, i.e. `n = 2m`, and `H2` is `k ≥ 2`.
-/

namespace OMA.R_oeis_a237588_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a237588

/-- The square case with `k = 1`, i.e. `n = 2m`. -/
def H1 : Prop :=
  ∀ n m : ℕ, Even n → n = 2 * m → Odd m → 1 < m → IsSquare m → a n ≠ 0

/-- The square case with `k ≥ 2`, i.e. `n` is divisible by `4`. -/
def H2 : Prop :=
  ∀ n k m : ℕ, Even n → n = 2 ^ k * m → 2 ≤ k → Odd m → 1 < m → IsSquare m → a n ≠ 0

lemma sigma_two_pow (k : ℕ) : ArithmeticFunction.sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [hpow]
    omega

lemma sum_mod_two_card (s : Finset ℕ) (h : ∀ x ∈ s, x % 2 = 1) :
    (∑ x ∈ s, x) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha' : a % 2 = 1 := h a (Finset.mem_insert_self _ _)
    have hs : ∀ x ∈ s, x % 2 = 1 := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have hS : (∑ x ∈ s, x) % 2 = s.card % 2 := ih hs
    rw [Nat.add_mod, ha', hS]
    omega

lemma even_prod {s : Finset ℕ} {f : ℕ → ℕ} :
    Even (∏ x ∈ s, f x) ↔ ∃ x ∈ s, Even (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.even_mul, ih]
    simp

lemma isSquare_of_even_factorization {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, Even (n.factorization p)) : IsSquare n := by
  let a := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  refine ⟨a, ?_⟩
  have hnprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Nat.prod_primeFactors_pow_factorization hn
  rw [hnprod]
  dsimp [a]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨k, hk⟩ := h p hp
  have hhalf : (n.factorization p) / 2 = k := by omega
  rw [hhalf, hk, pow_add]

lemma even_card_divisors_of_not_square {n : ℕ} (hn : n ≠ 0) (hns : ¬ IsSquare n) :
    Even n.divisors.card := by
  rw [Nat.card_divisors hn]
  by_contra h
  rw [even_prod] at h
  push Not at h
  apply hns
  apply isSquare_of_even_factorization hn
  intro p hp
  have hne : ¬ Even (n.factorization p + 1) := h p hp
  simpa [Nat.even_add_one] using hne

lemma sigma_even_of_odd_not_square {n : ℕ} (hn : Odd n) (hns : ¬ IsSquare n) :
    Even (ArithmeticFunction.sigma 1 n) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hns ⟨0, rfl⟩
  rw [ArithmeticFunction.sigma_one_apply]
  have hdiv : ∀ d ∈ n.divisors, d % 2 = 1 := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    rcases Odd.of_dvd_nat hn hdn with ⟨k, hk⟩
    omega
  have hsum := sum_mod_two_card n.divisors hdiv
  have hcard := even_card_divisors_of_not_square hn0 hns
  have hzero : (∑ x ∈ n.divisors, x) % 2 = 0 := by
    rw [hsum, Nat.even_iff.mp hcard]
  exact Nat.even_iff.mpr hzero

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1.H2 := by
  intro h1 h2 n he hn hpow
  have hn0 : n ≠ 0 := by omega
  obtain ⟨k, m, hm_odd, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hnm
    omega
  have hm1 : 1 < m := by
    have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hne1 : m ≠ 1 := by
      intro hm
      apply hpow k
      rw [hnm, hm, mul_one]
    omega
  by_cases hsq : IsSquare m
  · rcases k with _ | k'
    · rw [pow_zero, one_mul] at hnm
      exact absurd (by simpa [hnm] using he) (Nat.not_even_iff_odd.mpr hm_odd)
    · rcases k' with _ | k''
      · exact h1 n m he (by rw [hnm]; norm_num) hm_odd hm1 hsq
      · exact h2 n (k'' + 2) m he (by rw [hnm]) (by omega) hm_odd hm1 hsq
  · -- the non-square case: sigma(m) is even, so sigma(n) is even and a n is odd
    have hm_even_sigma : Even (ArithmeticFunction.sigma 1 m) :=
      sigma_even_of_odd_not_square hm_odd hsq
    have hcop : Nat.Coprime (2 ^ k) m :=
      Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm_odd)
    have hsig : ArithmeticFunction.sigma 1 n =
        ArithmeticFunction.sigma 1 (2 ^ k) * ArithmeticFunction.sigma 1 m := by
      rw [hnm]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    have hsig_even : Even (ArithmeticFunction.sigma 1 n) := by
      rw [hsig]
      exact Even.mul_left hm_even_sigma _
    obtain ⟨s, hs⟩ := hsig_even
    have hs' : ((s + s : ℕ) : ℤ) = 2 * (s : ℤ) := by
      push_cast
      ring
    rw [a, hs, hs']
    omega

end OMA.R_oeis_a237588_R1_H2_R1
