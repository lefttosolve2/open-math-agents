import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduce simultaneous divisibility to runs of individual witnesses and prime estimates. -/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

-- Positive upper density of runs of individual self-divisors.
def H1 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((range N).filter fun n => k < n ∧
      ∀ i ≤ k, n - i ∣ (n - i).centralBinom).card

-- Shifting the central binomial index up by i introduces only the
-- denominators m+1 through m+i, all units at primes p > i dividing m.
def H2 : Prop :=
  ∀ m i p : ℕ, 0 < m → p.Prime → i < p → m ∣ m.centralBinom →
    m.factorization p ≤ (m + i).centralBinom.factorization p

-- For fixed small primes the carry count typically grows, whereas
-- the orders of the finitely many shifted factors have geometric tails.
def H3 : Prop :=
  ∀ k d : ℕ, ∃ L : ℕ, ∀ N ≥ L,
    d * ((range N).filter fun n => ∃ i ≤ k, ∃ p ≤ k, p.Prime ∧
      n.centralBinom.factorization p <
        (k.factorial * (n - i)).factorization p).card ≤ N

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro runs transfer sparse k
  classical
  obtain ⟨d, hd⟩ := runs k
  obtain ⟨L, hL⟩ := sparse k d
  obtain ⟨N, hN, hcount⟩ := hd L
  have hbad := hL N hN
  by_contra! h
  apply (Nat.not_lt_of_ge hbad) (lt_of_lt_of_le hcount (Nat.mul_le_mul_left d
    (Finset.card_le_card ?_)))
  intro n hn
  obtain ⟨hr, hkn, hself⟩ := Finset.mem_filter.mp hn
  apply Finset.mem_filter.mpr
  refine ⟨hr, ?_⟩
  obtain ⟨i, hi, hfail⟩ := h n hkn
  have hm : n - i ≠ 0 := by omega
  have hf := Nat.factorial_ne_zero k
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hf hm) (Nat.centralBinom_ne_zero n)] at hfail
  change ¬ (∀ p, _ ≤ _) at hfail
  push Not at hfail
  obtain ⟨p, hp⟩ := hfail
  have hprime : p.Prime := by
    by_contra hnp
    have hz : (k.factorial * (n - i)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_prime _ hnp
    omega
  refine ⟨i, hi, ?_⟩
  refine ⟨p, ?_, hprime, hp⟩
  by_contra! hpk
  have ht := transfer (n - i) i p (by omega) hprime (by omega) (hself i hi)
  rw [Nat.sub_add_cancel (by omega : i ≤ n)] at ht
  have hnd : ¬ p ∣ k.factorial := by
    intro hdvd
    exact (Nat.not_le_of_lt hpk) ((Nat.Prime.dvd_factorial hprime).mp hdvd)
  exact
    (not_lt_of_ge ht (by simpa [Nat.factorization_mul hf hm,
      Nat.factorization_eq_zero_of_not_dvd hnd] using hp))

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
