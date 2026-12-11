import OMAReductions.R_oeis_a346211_R1

/-!
A common Kempner value k supplies distinct prime witnesses for m and m+1.
Each witness divides k and occurs to a higher exponent in its argument than
in (k-1)!. Coprimality also forces the product m(m+1) to divide k!.
The remaining cases are expressed as constrained consecutive divisors of k!,
with a separate case when the witnesses exhaust the prime factors of k.
-/

namespace OMA.R_oeis_a346211_R1_H2_R1

open OMA.S_oeis_a346211

private theorem kempner_spec {m : ℕ} (hm : 0 < m) :
    0 < K m ∧ m ∣ (K m).factorial := by
  have members : {k : ℕ | 0 < k ∧ m ∣ k.factorial}.Nonempty :=
    ⟨m, hm, Nat.dvd_factorial hm le_rfl⟩
  exact Nat.sInf_mem members

private theorem prime_witness {m k : ℕ} (hm : 1 < m) (hk : 1 < k)
    (value : K m = k) :
    ∃ p ∈ k.primeFactors, p ^ ((k - 1).factorial.factorization p + 1) ∣ m := by
  have current : m ∣ k.factorial := by
    rw [← value]
    exact (kempner_spec (by omega : 0 < m)).2
  have previous : ¬ m ∣ (k - 1).factorial := by
    intro divides
    have bound : K m ≤ k - 1 :=
      Nat.sInf_le (s := {j : ℕ | 0 < j ∧ m ∣ j.factorial}) ⟨by omega, divides⟩
    omega
  have gain : ∃ p, (k - 1).factorial.factorization p < m.factorization p := by
    by_contra! noGain
    apply previous
    exact (Nat.factorization_le_iff_dvd (by omega : m ≠ 0) (Nat.factorial_ne_zero _)).mp noGain
  obtain ⟨p, gain⟩ := gain
  have upper := (Nat.factorization_le_iff_dvd (by omega : m ≠ 0) (Nat.factorial_ne_zero _)).mpr current p
  have step : k.factorial = k * (k - 1).factorial := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Nat.factorial_succ]
  rw [step, Nat.factorization_mul (by omega : k ≠ 0) (Nat.factorial_ne_zero _), Finsupp.add_apply] at upper
  have primeFactor : p ∈ k.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have prime := (Nat.mem_primeFactors.mp primeFactor).1
  exact ⟨p, primeFactor, (prime.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mpr (by omega)⟩

/-- The case where the two witnesses account for all prime factors of k. -/
def H1 : Prop :=
  ∀ m k p q : ℕ, 60 < m → k.primeFactors.card = 2 →
    p ∈ k.primeFactors → q ∈ k.primeFactors → p ≠ q →
    p ^ ((k - 1).factorial.factorization p + 1) ∣ m →
    q ^ ((k - 1).factorial.factorization q + 1) ∣ m + 1 →
    ¬ m * (m + 1) ∣ k.factorial

/-- The case where k has at least one prime factor besides the witnesses. -/
def H2 : Prop :=
  ∀ m k p q : ℕ, 60 < m → 3 ≤ k.primeFactors.card →
    p ∈ k.primeFactors → q ∈ k.primeFactors → p ≠ q →
    p ^ ((k - 1).factorial.factorization p + 1) ∣ m →
    q ^ ((k - 1).factorial.factorization q + 1) ∣ m + 1 →
    ¬ m * (m + 1) ∣ k.factorial

theorem main : H1 → H2 → OMA.R_oeis_a346211_R1.H2 := by
  intro two many m tail same
  let k := K m
  have first := kempner_spec (by omega : 0 < m)
  have second : m + 1 ∣ k.factorial := by
    change m + 1 ∣ (K m).factorial
    rw [same]
    exact (kempner_spec (by omega : 0 < m + 1)).2
  have kLarge : 1 < k := by
    change 1 < K m
    by_contra! small
    have one : K m = 1 := by omega
    have divides : m ∣ 1 := by simpa [one] using first.2
    have := Nat.dvd_one.mp divides
    omega
  obtain ⟨p, hp, mp⟩ := prime_witness (by omega : 1 < m) kLarge (rfl : K m = k)
  obtain ⟨q, hq, mq⟩ := prime_witness (by omega : 1 < m + 1) kLarge same.symm
  have coprime : m.Coprime (m + 1) := by simp [Nat.Coprime]
  have distinct : p ≠ q := by
    intro eq
    subst q
    have left : p ∣ m := (dvd_pow_self p (by omega)).trans mp
    have right : p ∣ m + 1 := (dvd_pow_self p (by omega)).trans mq
    have d := Nat.dvd_gcd left right
    rw [coprime.gcd_eq_one] at d
    exact (Nat.mem_primeFactors.mp hp).1.not_dvd_one d
  have support : 2 ≤ k.primeFactors.card := by
    have subset : ({p, q} : Finset ℕ) ⊆ k.primeFactors := by
      intro r member
      rcases Finset.mem_insert.mp member with rfl | singleton
      · exact hp
      · simpa only [Finset.mem_singleton.mp singleton] using hq
    simpa [distinct] using Finset.card_le_card subset
  have together : m * (m + 1) ∣ k.factorial := coprime.mul_dvd_of_dvd_of_dvd first.2 second
  by_cases count : k.primeFactors.card = 2
  · exact two m k p q tail count hp hq distinct mp mq together
  · exact many m k p q tail (by omega) hp hq distinct mp mq together

end OMA.R_oeis_a346211_R1_H2_R1
