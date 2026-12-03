import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1

/-!
# Erdos647 step `variants.infinite.R1.H1.R1.H1`: the divisor count bridge.

The hypothesis bounds the divisor count of `m = 2520 * t - j` by splitting the prime exponents in
two: the primes at most `B` contribute the product of `(e_p + 1)`, and the primes above `B`
contribute only the much cruder `2 ^ (sum of e_p)`. Since `e + 1 <= 2 ^ e` for every `e`, the
product over the remaining primes is at most `2 ^ (sum of e_p)`, so the true divisor count
`prod (e_p + 1) = m.divisors.card` also satisfies the bound.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1.H1 := by
  intro hyp K
  obtain ⟨t, hKt, hprime, hdiv⟩ := hyp K
  refine ⟨t, hKt, hprime, fun j hj1 hjK hjnot => ?_⟩
  obtain ⟨B, hB⟩ := hdiv j hj1 hjK hjnot
  have hmn0 : 2520 * t - j ≠ 0 := by omega
  have hsmall : ∀ p ∈ (2520 * t - j).primeFactors.filter (B < ·),
      (2520 * t - j).factorization p + 1 ≤ 2 ^ (2520 * t - j).factorization p :=
    fun p _ => Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := (2520 * t - j).factorization p))
  have hle : (∏ p ∈ (2520 * t - j).primeFactors.filter (B < ·),
        ((2520 * t - j).factorization p + 1))
      ≤ ∏ p ∈ (2520 * t - j).primeFactors.filter (B < ·),
          2 ^ (2520 * t - j).factorization p :=
    Finset.prod_le_prod (fun p _ => Nat.zero_le _) hsmall
  have hpow : (∏ p ∈ (2520 * t - j).primeFactors.filter (B < ·),
        2 ^ (2520 * t - j).factorization p)
      = 2 ^ ∑ p ∈ (2520 * t - j).primeFactors.filter (B < ·), (2520 * t - j).factorization p :=
    Finset.prod_pow_eq_pow_sum _ _ 2
  have hsplit : (∏ p ∈ (2520 * t - j).primeFactors.filter (· ≤ B),
        ((2520 * t - j).factorization p + 1)) *
      (∏ p ∈ (2520 * t - j).primeFactors.filter (B < ·),
        ((2520 * t - j).factorization p + 1))
      = ∏ p ∈ (2520 * t - j).primeFactors, ((2520 * t - j).factorization p + 1) := by
    have h := Finset.prod_filter_mul_prod_filter_not (s := (2520 * t - j).primeFactors)
      (p := fun p => p ≤ B) (f := fun p => (2520 * t - j).factorization p + 1)
    simpa [not_le] using h
  rw [Nat.card_divisors hmn0, ← hsplit]
  refine le_trans (Nat.mul_le_mul_left _ (hle.trans (le_of_eq hpow))) ?_
  exact hB
