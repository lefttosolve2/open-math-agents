import OMAStatements.S_mo_432649
import Mathlib
open Finset ArithmeticFunction

/-!
Let Pr be the indicator of the primes and λ the Liouville function. For m ≥ 1,
(λ * Pr)(m) = ∑_{p ∣ m} λ(m/p) = -ω(m) λ(m), since λ(m) = λ(p) λ(m/p) = -λ(m/p).
Summing over m ≤ n and using ∑_{m ≤ n} (λ * Pr)(m) = ∑_{v ≤ n} λ(v) π(n/v) gives
∑_{v ≤ n} (π(n/v) + ω(v)) λ(v) = 0; the term v = 1 is π(n), which gives the formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432649.main := by
  intro n
  let Pr : ArithmeticFunction ℤ :=
    { toFun := fun v ↦ if v.Prime then 1 else 0, map_zero' := if_neg Nat.not_prime_zero }
  have hpi : ∀ k, ∑ m ∈ Ioc 0 k, Pr m = (Nat.primeCounting k : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : Nat.primeCounting (k + 1) = Nat.primeCounting k + if (k + 1).Prime then 1 else 0 :=
        Nat.count_succ _ _
      rw [sum_Ioc_succ_top (Nat.zero_le k), ih, hc]
      by_cases h : (k + 1).Prime <;> simp [Pr, h]
  have hconv : ∀ m, 0 < m → (liouville * Pr) m =
      -((m.primeFactors.card : ℤ) * (-1) ^ cardFactors m) := by
    intro m hm
    have hterm : ∀ i ∈ m.divisors, liouville (m / i) * Pr i =
        if i.Prime then -((-1 : ℤ) ^ cardFactors m) else 0 := by
      intro i hi
      rw [Nat.mem_divisors] at hi
      by_cases hp : i.Prime
      · have hPi : Pr i = 1 := by simp [Pr, hp]
        have hl : liouville m =
            liouville i * liouville (m / i) := by
          rw [← liouville_apply_mul, Nat.mul_div_cancel' hi.1]
        rw [if_pos hp, hPi, ← liouville_apply hm.ne', hl,
          liouville_apply hp.ne_zero,
          cardFactors_apply_prime hp]
        ring
      · have hPi : Pr i = 0 := by simp [Pr, hp]
        rw [if_neg hp, hPi, mul_zero]
    rw [mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun a b ↦ liouville a * Pr b),
      sum_congr rfl hterm, ← sum_filter,
      ← Nat.primeFactors_eq_to_filter_divisors_prime, sum_const, nsmul_eq_mul]
    ring
  have key := sum_Ioc_mul_eq_sum_sum liouville Pr n
  have e1 : ∀ m ∈ Ioc 0 n, (liouville * Pr) m =
      -((m.primeFactors.card : ℤ) * (-1) ^ cardFactors m) :=
    fun m hm ↦ hconv m (mem_Ioc.1 hm).1
  have e2 : ∀ v ∈ Ioc 0 n,
      liouville v * ∑ m ∈ Ioc 0 (n / v), Pr m =
        (Nat.primeCounting (n / v) : ℤ) * (-1) ^ cardFactors v := by
    intro v hv
    rw [hpi, liouville_apply (mem_Ioc.1 hv).1.ne', mul_comm]
  rw [sum_congr rfl e1, sum_congr rfl e2] at key
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Icc_eq_empty (by norm_num)]
    simp
  have h01 : Ioc 0 1 = {1} := by
    ext v
    simp only [mem_Ioc, mem_singleton]
    omega
  have hI : Icc 2 n = Ioc 1 n := by
    ext v
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [← sum_Ioc_consecutive _ (Nat.zero_le 1) hn,
    ← sum_Ioc_consecutive _ (Nat.zero_le 1) hn, h01, sum_singleton,
    sum_singleton, Nat.primeFactors_one, card_empty, Nat.cast_zero,
    cardFactors_one, Nat.div_one, sum_neg_distrib] at key
  rw [hI, sum_congr rfl (fun v _ ↦ add_mul _ _ _), sum_add_distrib]
  linear_combination -key
