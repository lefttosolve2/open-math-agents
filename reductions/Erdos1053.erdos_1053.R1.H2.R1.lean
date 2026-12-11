import OMAReductions.R_Erdos1053_erdos_1053_R1

/-!
Let P be the largest prime factor of a multiperfect number n. Every prime
r at least five dividing n with 2r > P+1 must divide the divisor sum of a
prime-power factor with exponent at least two. An exponent-one factor
contributes q+1, which is smaller than 2r and cannot equal the prime r.
Numbers supported on 2 and 3 have bounded multiplier. The residual cases
distinguish whether n has any exponent-one factors.

The largest-prime argument for squarefree numbers also appears in the
Erdős Problem a Day working report for 1053.
-/

namespace OMA.R_Erdos1053_erdos_1053_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private theorem exponent_pos {n q : ℕ} (hq : q ∈ n.primeFactors) : 0 < n.factorization q := by
  have hs : q ∈ n.factorization.support := by simpa using hq
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)

private theorem sum_powers_le (p a : ℕ) (hp : 2 ≤ p) :
    ∑ i ∈ range (a+1), p^i ≤ 2 * p^a := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [sum_range_succ, pow_succ]
      have compare : 2 * p^a ≤ p^a * p := by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left _ hp
      omega

private theorem bounded_multiplier {n k : ℕ} (hn : 0 < n) (perfect : σ 1 n = k * n)
    (support : ∀ q ∈ n.primeFactors, q < 5) : k ≤ 4 := by
  have contained : n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    rcases prime.eq_two_or_odd with eq | odd
    · simp [eq]
    · have q3 : q = 3 := by have := support q hq; have := prime.two_le; omega
      simp [q3]
  have card : n.primeFactors.card ≤ 2 := by simpa using card_le_card contained
  have reconstructed : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.ne'
  have bound : σ 1 n ≤ 2 ^ n.primeFactors.card * n := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
    simp only [mul_one]
    calc
      (∏ q ∈ n.primeFactors, ∑ i ∈ range (n.factorization q + 1), q ^ i) ≤
          ∏ q ∈ n.primeFactors, 2 * q ^ n.factorization q :=
        prod_le_prod' (fun q hq => sum_powers_le q _ (Nat.prime_of_mem_primeFactors hq).two_le)
      _ = _ := by rw [prod_mul_distrib, prod_const, reconstructed]
  rw [perfect] at bound
  have cancel : k ≤ 2 ^ n.primeFactors.card := Nat.le_of_mul_le_mul_right bound hn
  exact cancel.trans (by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) card))

private theorem upper_band_witness {n k P r : ℕ} (hn : 0 < n) (perfect : σ 1 n = k*n)
    (largest : ∀ q ∈ n.primeFactors, q ≤ P) (hr : r ∈ n.primeFactors)
    (large : 5 ≤ r) (band : P+1 < 2*r) :
    ∃ q ∈ n.primeFactors, 2 ≤ n.factorization q ∧ r ∣ σ 1 (q^n.factorization q) := by
  have rPrime := Nat.prime_of_mem_primeFactors hr
  have divides : r ∣ σ 1 n := by
    rw [perfect]
    exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hr).2.1 _
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne'] at divides
  simp only [mul_one] at divides
  obtain ⟨q, hq, hdiv⟩ := (rPrime.prime.dvd_finsetProd_iff _).mp divides
  have qPrime := Nat.prime_of_mem_primeFactors hq
  have exp : 2 ≤ n.factorization q := by
    by_contra! small
    have eq : n.factorization q = 1 := by have := exponent_pos hq; omega
    have short : r ∣ q + 1 := by simpa [eq, sum_range_succ, add_comm] using hdiv
    obtain ⟨a, ha⟩ := short
    have aPos : 0 < a := by by_contra! ha0; simp [show a = 0 by omega] at ha
    have aOne : a = 1 := by
      by_contra differ
      have ge : 2*r ≤ r*a := by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
      have := largest q hq
      omega
    have eqr : q + 1 = r := by simpa [aOne] using ha
    have rOdd : r % 2 = 1 := rPrime.eq_two_or_odd.resolve_left (by omega)
    rcases qPrime.eq_two_or_odd with q2 | qOdd <;> omega
  exact ⟨q, hq, exp, by simpa only [sigma_one_apply_prime_pow qPrime] using hdiv⟩

/-- The residual cases in which every prime factor is repeated. -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n k P : ℕ, N ≤ n → 0 < n → σ 1 n = k*n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    (∀ q ∈ n.primeFactors, 2 ≤ n.factorization q) →
    (∀ r ∈ n.primeFactors, 5 ≤ r → P+1 < 2*r →
      ∃ q ∈ n.primeFactors, 2 ≤ n.factorization q ∧ r ∣ σ 1 (q^n.factorization q)) →
    2^(2^(C*k)) ≤ n

/-- The residual cases combining exponent-one and repeated prime factors. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n k P : ℕ, N ≤ n → 0 < n → σ 1 n = k*n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    (∃ q ∈ n.primeFactors, n.factorization q = 1) →
    (∀ r ∈ n.primeFactors, 5 ≤ r → P+1 < 2*r →
      ∃ q ∈ n.primeFactors, 2 ≤ n.factorization q ∧ r ∣ σ 1 (q^n.factorization q)) →
    2^(2^(C*k)) ≤ n

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_R1.H2 := by
  intro repeated mixed C hC
  obtain ⟨Nr, hr⟩ := repeated C hC
  obtain ⟨Nm, hm⟩ := mixed C hC
  refine ⟨max (max Nr Nm) (2^(2^(C*4))), ?_⟩
  intro n k hn positive perfect
  have both : max Nr Nm ≤ n := (le_max_left _ _).trans hn
  by_cases restricted : ∀ q ∈ n.primeFactors, q < 5
  · have hk := bounded_multiplier positive perfect restricted
    have hpow : 2^(2^(C*k)) ≤ 2^(2^(C*4)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left C hk))
    exact hpow.trans ((le_max_right _ _).trans hn)
  push Not at restricted
  obtain ⟨p, hp, large⟩ := restricted
  let P := n.primeFactors.max' ⟨p, hp⟩
  have hP : P ∈ n.primeFactors := max'_mem _ _
  have largest (q : ℕ) (hq : q ∈ n.primeFactors) : q ≤ P := le_max' _ _ hq
  have size : 5 ≤ P := large.trans (largest p hp)
  have witnesses (r : ℕ) (hr : r ∈ n.primeFactors) (big : 5 ≤ r) (band : P+1 < 2*r) :=
    upper_band_witness positive perfect largest hr big band
  by_cases allRepeated : ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q
  · exact hr n k P ((le_max_left _ _).trans both) positive perfect hP size largest allRepeated witnesses
  · push Not at allRepeated
    obtain ⟨q, hq, low⟩ := allRepeated
    have qOne : n.factorization q = 1 := by have := exponent_pos hq; omega
    exact hm n k P ((le_max_right _ _).trans both) positive perfect hP size largest ⟨q,hq,qOne⟩ witnesses

end OMA.R_Erdos1053_erdos_1053_R1_H2_R1
