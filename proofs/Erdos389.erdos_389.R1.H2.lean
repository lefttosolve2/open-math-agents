import OMAReductions.R_Erdos389_erdos_389_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

namespace OMA.R_Erdos389_erdos_389_R1_H2_R1

/-- Legendre's calculation for primes above the smoothness bound: failure of the valuation
inequality would put such a prime in one of the excluded blocks `k + s`. -/
def H1 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    (∀ s : ℕ, n - 1 < 2 * s → s ≤ n - 1 → ∀ p : ℕ, p.Prime → p ∣ k + s →
      p ≤ max (n - 1) (Nat.sqrt (n + 2 * k - 1))) →
    ∀ p : ℕ, p.Prime → max (n - 1) (Nat.sqrt (n + 2 * k - 1)) < p →
      padicValNat p (∏ i ∈ Finset.range k, (n + i)) ≤
        padicValNat p (∏ i ∈ Finset.range k, (n + k + i))

/-- Factorization bookkeeping: if every prime occurs at least as often in the second consecutive
product as in the first, the first product divides the second. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    (∀ p : ℕ, p.Prime →
      padicValNat p (∏ i ∈ Finset.range k, (n + i)) ≤
        padicValNat p (∏ i ∈ Finset.range k, (n + k + i))) →
    ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)

theorem main : H1 → H2 → OMA.R_Erdos389_erdos_389_R1.H2 := by
  intro hlarge hdiv n k hn hk hsmooth hsmall
  refine hdiv n k hn hk fun p hp => ?_
  by_cases hpB : p ≤ max (n - 1) (Nat.sqrt (n + 2 * k - 1))
  · exact hsmall p hp hpB
  · exact hlarge n k hn hk hsmooth p hp (Nat.lt_of_not_ge hpB)

end OMA.R_Erdos389_erdos_389_R1_H2_R1


/-!
# Step H1 of the reduction Erdos389.erdos_389.R1.H2.R1

Write n = m + 1. A prime p above the bound satisfies m < p and m + 2k < p ^ 2, so Legendre's
formula gives the valuation of N! as N / p for every N up to m + 2k. The two products are
quotients of factorials, hence their valuations are a = (m + k) / p and
(m + 2k) / p - (m + k) / p. If 2 a p exceeded m + 2k, the number s = a p - k would satisfy
m < 2 s and s ≤ m with p dividing k + s = a p, which the hypothesis forbids. Hence
2 a ≤ (m + 2k) / p, which is the claim.
-/


/-- Legendre's formula below the square of the prime. -/
theorem F {p N : ℕ} [Fact p.Prime] (h : N < p ^ 2) :
    padicValNat p N.factorial = N / p := by
  rw [padicValNat_factorial (b := 2) (Nat.log_lt_of_lt_pow' two_ne_zero h)]
  simp

/-- The valuation of a product of consecutive integers as a difference of factorial valuations. -/
theorem P {p : ℕ} [Fact p.Prime] (m k : ℕ) :
    padicValNat p (∏ i ∈ Finset.range k, (m + 1 + i)) + padicValNat p m.factorial =
      padicValNat p (m + k).factorial := by
  rw [← Nat.ascFactorial_eq_prod_range, ← Nat.factorial_mul_ascFactorial,
    padicValNat.mul (Nat.factorial_ne_zero m)
      (Nat.ascFactorial_pos m k).ne',
    add_comm]


theorem Erdos389_erdos_389_R1_H2_case1Proof : OMA.R_Erdos389_erdos_389_R1_H2_R1.H1 := by
  intro n k hn hk hs p hp hpB
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmp : m < p := lt_of_le_of_lt (by simp) hpB
  have hsq : m + 2 * k < p ^ 2 := by
    have h := Nat.sqrt_lt'.mp (lt_of_le_of_lt (le_max_right _ _) hpB)
    have e : m + 1 + 2 * k - 1 = m + 2 * k := by omega
    rwa [e] at h
  have v1 := P (p := p) m k
  have v2 := P (p := p) (m + k) k
  have e2 : m + 1 + k = m + k + 1 := by omega
  rw [e2]
  rw [F (by omega),
    F (by omega), Nat.div_eq_of_lt hmp] at v1
  rw [F (by omega),
    F (by omega)] at v2
  have e3 : m + k + k = m + 2 * k := by omega
  rw [e3] at v2
  set a := (m + k) / p with ha
  have hap : a * p ≤ m + k := Nat.div_mul_le_self (m + k) p
  have key : 2 * a * p ≤ m + 2 * k := by
    by_contra! hcon
    set c := a * p with hc
    have h2c : 2 * a * p = 2 * c := by rw [hc]; ring
    rw [h2c] at hcon
    have hkc : k + (c - k) = c := by omega
    have hdvd : p ∣ k + (c - k) := by rw [hkc, hc]; exact Dvd.intro_left a rfl
    have hle := hs (c - k) (by omega) (by omega) p hp hdvd
    omega
  have hdiv : 2 * a ≤ (m + 2 * k) / p := (Nat.le_div_iff_mul_le hp.pos).mpr key
  omega


-- Compare prime exponents in the factorizations of the two nonzero products.
theorem Erdos389_erdos_389_R1_H2_case2Proof : OMA.R_Erdos389_erdos_389_R1_H2_R1.H2 := by
  intro n k hn _ hval
  have hleft : (∏ i ∈ Finset.range k, (n + i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by omega
  have hright : (∏ i ∈ Finset.range k, (n + k + i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by omega
  apply (Nat.factorization_le_iff_dvd hleft hright).mp
  intro p
  by_cases hp : p.Prime
  · simpa only [Nat.factorization_def _ hp] using hval p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]


theorem OMA.solution : OMA.R_Erdos389_erdos_389_R1.H2 :=
  OMA.R_Erdos389_erdos_389_R1_H2_R1.main Erdos389_erdos_389_R1_H2_case1Proof Erdos389_erdos_389_R1_H2_case2Proof
