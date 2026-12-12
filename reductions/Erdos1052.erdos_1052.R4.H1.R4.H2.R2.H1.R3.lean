import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2

/-! Count terminal primes by assigning each non-dyadic shift an odd prime divisor. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R3

open Finset

/-- Bound the simple odd prime divisors whose successor has only dyadic support. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      (p + 1).primeFactors ⊆ {2})).card ≤ A

/-- Bound the total multiplicity of the repeated odd primes in the factorization. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      n.factorization q) ≤ B

lemma shared_shift_bound {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hodd : q ≠ 2) (s : Finset ℕ) (hs : s ⊆ n.primeFactors)
    (he : ∀ p ∈ s, n.factorization p = 1 ∧ q ∣ p + 1) :
    s.card ≤ n.factorization q := by
  have hprod := prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hs
  rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hprod
  have hd : (∏ _p ∈ s, q) ∣ ∏ p ∈ s, (1 + p ^ n.factorization p) := by
    apply prod_dvd_prod_of_dvd
    intro p hp
    simpa [(he p hp).1, add_comm] using (he p hp).2
  have hpow : q ^ s.card ∣ 2 * n := by simpa using hd.trans hprod
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.ne_zero)
    (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr hpow q
  simpa [hq.factorization_pow, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hodd] using h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B + A, ?_⟩
  intro n S hn _ _ _
  let T := S.filter (fun p => ∀ q ∈ (p + 1).primeFactors, q = 2 ∨ 2 ≤ n.factorization q)
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
    (p + 1).primeFactors ⊆ {2})
  let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
  let U := T \ P
  have simple {p : ℕ} (hp : p ∈ U) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
    mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
  have pick (p : ℕ) (hp : p ∈ U) : ∃ q ∈ R, q ∣ p + 1 := by
    obtain ⟨ht, hnp⟩ := mem_sdiff.mp hp
    obtain ⟨hm, ho, he⟩ := simple hp
    have h : ¬ ∀ q ∈ (p + 1).primeFactors, q = 2 :=
      fun h => hnp (mem_filter.mpr ⟨hm, ho, he, fun q hq => mem_singleton.mpr (h q hq)⟩)
    push Not at h
    obtain ⟨q, hq, hne⟩ := h
    have hv := ((mem_filter.mp ht).2 q hq).resolve_left hne
    have hmem : q ∈ n.primeFactors := by
      by_contra hh
      have hz : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hh
      omega
    exact ⟨q, mem_filter.mpr ⟨hmem, hne, hv⟩, Nat.dvd_of_mem_primeFactors hq⟩
  let f (p : ℕ) := if h : p ∈ U then (pick p h).choose else 0
  have spec {p : ℕ} (hp : p ∈ U) : f p ∈ R ∧ f p ∣ p + 1 := by
    simpa [f, hp] using (pick p hp).choose_spec
  have hc : U.card ≤ ∑ q ∈ R, n.factorization q := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := R) (fun p hp => (spec hp).1)]
    apply sum_le_sum
    intro q hq
    apply shared_shift_bound hn (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)
      (mem_filter.mp hq).2.1
    · intro p hp
      exact (simple (mem_filter.mp hp).1).1
    · intro p hp
      obtain ⟨hu, rfl⟩ := mem_filter.mp hp
      exact ⟨(simple hu).2.2, (spec hu).2⟩
  exact (card_le_card_sdiff_add_card (s := T) (t := P)).trans
    (Nat.add_le_add (hc.trans (hB n hn)) (hA n hn))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R3
