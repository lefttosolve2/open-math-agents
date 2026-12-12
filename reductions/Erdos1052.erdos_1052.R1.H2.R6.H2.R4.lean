import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6

/-! The two-adic valuation of the unitary divisor sum splits over the primes
dividing 2^a + 1 and the remaining prime components, where a = v₂(n). -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R4

/-- A bound for the contribution from primes of the Fermat-type factor, valid
for arbitrary component exponents. For positive a, a prime divisor p of
2^a + 1 cannot be 7 modulo 8, since then 2 has odd order modulo p.
Thus v₂(1 + p^e) is at most two. The inequality
4 ^ v₂(1 + p^e) ≤ p holds except possibly at 3 and 11. Their combined
loss is at most (16/3)(16/11) < 8, and the distinct primes multiply
to at most 2^a + 1. -/
def H1 : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ) (e : ℕ → ℕ), 0 < a →
    (∀ p ∈ S, p.Prime ∧ p ∣ 2 ^ a + 1) →
    2 * (∑ p ∈ S, (1 + p ^ e p).factorization 2) ≤ a + 3

/-- Bound the number of prime components outside the divisors of 2^a + 1. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    (n.primeFactors.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1)).card ≤ K

/-- Bound the contribution of a single outside component. For an odd prime
and even exponent it is one, and for an odd exponent it is v₂(p + 1). -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ p ∈ n.primeFactors, ¬ p ∣ 2 ^ padicValNat 2 n + 1 →
      (1 + p ^ n.factorization p).factorization 2 ≤ L

lemma valuation_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2) =
      1 + padicValNat 2 n := by
  have h := congrArg (fun m : ℕ => m.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at h
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two] at h
  exact h

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H2 := by
  rintro hInside ⟨K, hCount⟩ ⟨L, hLocal⟩
  refine ⟨2 * (K * L) + 1, fun n hn hsq hcop => ?_⟩
  let a := padicValNat 2 n
  change a ≤ _
  by_cases ha : a = 0
  · simp [ha]
  let divides := fun p : ℕ => p ∣ 2 ^ a + 1
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have hIn := hInside a (n.primeFactors.filter divides) n.factorization
    (Nat.pos_of_ne_zero ha) (fun p hp => by
      obtain ⟨hpn, hpd⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hpn, hpd⟩)
  change 2 * (∑ p ∈ n.primeFactors.filter divides, w p) ≤ a + 3 at hIn
  have hOut : (∑ p ∈ n.primeFactors.filter (fun p => ¬ divides p), w p) ≤ K * L := by
    calc
      _ ≤ ∑ _p ∈ n.primeFactors.filter (fun p => ¬ divides p), L := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpn, hpd⟩ := Finset.mem_filter.mp hp
        exact hLocal n hn hsq hcop p hpn hpd
      _ = (n.primeFactors.filter (fun p => ¬ divides p)).card * L := by simp
      _ ≤ K * L := Nat.mul_le_mul_right L (hCount n hn hsq hcop)
  have hTotal := (Finset.sum_filter_add_sum_filter_not n.primeFactors divides w).trans
    (valuation_balance hn)
  let inside := ∑ p ∈ n.primeFactors.filter divides, w p
  let outside := ∑ p ∈ n.primeFactors.filter (fun p => ¬ divides p), w p
  change inside + outside = 1 + a at hTotal
  change 2 * inside ≤ a + 3 at hIn
  change outside ≤ K * L at hOut
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R4
