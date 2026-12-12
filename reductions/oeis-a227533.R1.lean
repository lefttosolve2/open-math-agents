import OMAStatements.S_oeis_a227533

/-!
Euler's formula turns a power-totient witness into a finite set of primes
and a quotient supported on that set. This gives witnesses for every even
base whose prime support is closed under prime factors of p−1. An offending
prime cannot be in the witness support, so its entire exponent comes from
the shifted-prime product. The remaining cases split by the number of
such primes.
-/

namespace OMA.R_oeis_a227533_R1

open OMA.S_oeis_a227533
open scoped BigOperators

private def shift (s : Finset ℕ) : ℕ := ∏ p ∈ s, (p - 1)

private def bad (b : ℕ) : Finset ℕ :=
  b.primeFactors.filter fun p => ¬ (p - 1).primeFactors ⊆ b.primeFactors

private theorem shift_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 0 < shift s := by
  exact Finset.prod_pos fun p hp => by have := (hs p hp).two_le; omega

private theorem shift_support {s u : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hu : ∀ p ∈ s, (p - 1).primeFactors ⊆ u) : (shift s).primeFactors ⊆ u := by
  induction s using Finset.induction_on with
  | empty => simp [shift]
  | insert p s hp ih =>
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hp' := hs p (Finset.mem_insert_self p s)
    rw [shift, Finset.prod_insert hp]
    change ((p - 1) * shift s).primeFactors ⊆ u
    have hp0 : p - 1 ≠ 0 := by have := hp'.two_le; omega
    rw [Nat.primeFactors_mul hp0 (shift_pos hs').ne']
    exact Finset.union_subset (hu p (Finset.mem_insert_self p s))
      (ih hs' fun q hq => hu q (Finset.mem_insert_of_mem hq))

private theorem witness_totient {s : Finset ℕ} {t : ℕ} (hs : ∀ p ∈ s, p.Prime)
    (ht : t ≠ 0) (hts : t.primeFactors ⊆ s) :
    Nat.totient (t * ∏ p ∈ s, p) = t * shift s := by
  have hprod : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hs p hp).pos
  have hpf : (t * ∏ p ∈ s, p).primeFactors = s := by
    rw [Nat.primeFactors_mul ht hprod.ne', Nat.primeFactors_prod hs,
      Finset.union_eq_right.mpr hts]
  rw [Nat.totient_eq_div_primeFactors_mul, hpf, Nat.mul_div_cancel _ hprod]
  rfl

/-- Characterize the existence of a totient witness using a finite prime set. -/
theorem support_criterion {b e : ℕ} (hb : b ≠ 0) :
    IsTotient (b ^ e) ↔ ∃ s : Finset ℕ, ∃ t : ℕ,
      (∀ p ∈ s, p.Prime) ∧ t.primeFactors ⊆ s ∧ t * shift s = b ^ e := by
  constructor
  · rintro ⟨m, hm⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (pow_ne_zero e hb) (by simpa using hm.symm)
    let r := ∏ p ∈ m.primeFactors, p
    have hr : r ∣ m := Nat.prod_primeFactors_dvd m
    refine ⟨m.primeFactors, m / r, fun _ hp => Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
    · exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hr) hm0
    · exact (Nat.totient_eq_div_primeFactors_mul m).symm.trans hm
  · rintro ⟨s, t, hs, ht, he⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact (pow_ne_zero e hb) (by simpa using he.symm)
    exact ⟨t * ∏ p ∈ s, p, (witness_totient hs ht0 ht).trans he⟩

private theorem closed_witness {b : ℕ} (hb : b ≠ 0) (hc : bad b = ∅) :
    ∃ e : ℕ, 1 < e ∧ IsTotient (b ^ e) := by
  let s := b.primeFactors
  have hs : ∀ p ∈ s, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hsupport : (shift s).primeFactors ⊆ b.primeFactors := by
    apply shift_support hs
    intro p hp
    by_contra hn
    have hbad : p ∈ bad b := Finset.mem_filter.mpr ⟨hp, hn⟩
    simp [hc] at hbad
  obtain ⟨e, he⟩ := (Nat.exists_dvd_pow_iff (shift_pos hs).ne' hb).mpr hsupport
  have hd : shift s ∣ b ^ (e + 2) := by
    rw [pow_add]
    exact he.trans (dvd_mul_right _ _)
  have hq : (b ^ (e + 2) / shift s).primeFactors ⊆ s := by
    have h := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (pow_ne_zero (e + 2) hb)
    rwa [Nat.primeFactors_pow _ (by omega : e + 2 ≠ 0)] at h
  refine ⟨e + 2, by omega, (support_criterion hb).mpr ⟨s, _, hs, hq, ?_⟩⟩
  exact Nat.div_mul_cancel hd

private theorem bad_valuation {b e t : ℕ} {s : Finset ℕ} (hb : b ≠ 0) (he : e ≠ 0)
    (hs : ∀ p ∈ s, p.Prime) (ht : t.primeFactors ⊆ s) (hprod : t * shift s = b ^ e)
    {p : ℕ} (hp : p ∈ bad b) : p ∉ s ∧ (shift s).factorization p = e * b.factorization p := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero e hb) (by simpa using hprod.symm)
  have hp' := Finset.mem_filter.mp hp
  have hn : p ∉ s := by
    intro hps
    apply hp'.2
    have hd : p - 1 ∣ shift s := Finset.dvd_prod_of_mem (fun q : ℕ => q - 1) hps
    have hz : p - 1 ∣ b ^ e := by
      rw [← hprod]
      exact hd.trans (dvd_mul_left _ _)
    have h := Nat.primeFactors_mono hz (pow_ne_zero e hb)
    rwa [Nat.primeFactors_pow _ he] at h
  refine ⟨hn, ?_⟩
  have hz : t.factorization p = 0 := Finsupp.notMem_support_iff.mp fun h => hn (ht h)
  have hv := congrArg (fun m : ℕ => m.factorization p) hprod
  change (t * shift s).factorization p = (b ^ e).factorization p at hv
  rw [Nat.factorization_mul ht0 (shift_pos hs).ne', Nat.factorization_pow] at hv
  simpa [hz] using hv

private def Balanced (b : ℕ) : Prop := ∃ s : Finset ℕ, ∃ e t : ℕ,
  1 < e ∧ (∀ p ∈ s, p.Prime) ∧ t.primeFactors ⊆ s ∧ t * shift s = b ^ e ∧
    ∀ p ∈ bad b, p ∉ s ∧ (shift s).factorization p = e * b.factorization p

/-- A single offending prime must get its full exponent from shifted primes. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → (bad (2 * n)).card = 1 → Balanced (2 * n)

/-- With several offending primes, the shifted product must balance all of them. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 2 ≤ (bad (2 * n)).card → Balanced (2 * n)

/-- The balancing requirements are necessary as well as sufficient. -/
theorem balanced_iff {b : ℕ} (hb : b ≠ 0) : Balanced b ↔ ∃ e : ℕ, 1 < e ∧ IsTotient (b ^ e) := by
  constructor
  · rintro ⟨s, e, t, he, hs, ht, hprod, _⟩
    exact ⟨e, he, (support_criterion hb).mpr ⟨s, t, hs, ht, hprod⟩⟩
  · rintro ⟨e, he, hw⟩
    obtain ⟨s, t, hs, ht, hprod⟩ := (support_criterion hb).mp hw
    exact ⟨s, e, t, he, hs, ht, hprod, fun _ hp => bad_valuation hb (by omega) hs ht hprod hp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227533.main := by
  intro h₁ h₂ n hn
  have hb : 2 * n ≠ 0 := by omega
  have hw : ∃ e : ℕ, 1 < e ∧ IsTotient ((2 * n) ^ e) := by
    by_cases hz : (bad (2 * n)).card = 0
    · exact closed_witness hb (Finset.card_eq_zero.mp hz)
    by_cases h1 : (bad (2 * n)).card = 1
    · exact (balanced_iff hb).mp (h₁ n hn h1)
    · exact (balanced_iff hb).mp (h₂ n hn (by omega))
  have hw' : {e : ℕ | 1 < e ∧ IsTotient ((2 * n) ^ e)}.Nonempty := hw
  have hm := Nat.sInf_mem hw'
  exact Nat.zero_lt_of_lt hm.1

end OMA.R_oeis_a227533_R1
