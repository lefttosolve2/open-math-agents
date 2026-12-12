import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R3

open Finset

/-- Bound the 2-adic order of the predecessor of a simple odd prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      (p - 1).factorization 2 ≤ A

/-- Bound the exceptional simple primes for which the half-shift is composite
or one. Only these vertices can have an outgoing edge with cofactor above two. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      ¬ ((p + 1) / 2).Prime)).card ≤ B

lemma chain_bound (A : ℕ) (S E : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (cap : ∀ p ∈ S, (p - 1).factorization 2 ≤ A)
    (exc : ∀ p ∈ S, ¬ ((p + 1) / 2).Prime → p ∈ E)
    (p : ℕ) (l : List ℕ) (hs : ∀ x ∈ p :: l, x ∈ S)
    (hc : (p :: l).IsChain (fun x y => y < x ∧ y ∣ x + 1)) :
    l.length ≤ (E.filter (· ≤ p)).card * (A + 1) + (p - 1).factorization 2 := by
  induction l generalizing p with
  | nil => simp
  | cons q l ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hs
    have hq := ht q (by simp)
    obtain ⟨⟨hlt, hd⟩, htail⟩ := List.isChain_cons_cons.mp hc
    have hb := ih q ht htail
    have hsub : E.filter (· ≤ q) ⊆ E.filter (· ≤ p) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hlt.le⟩
    by_cases he : ((p + 1) / 2).Prime
    · have hop := (prime p hp).1.eq_two_or_odd.resolve_left (prime p hp).2
      have hdouble : p + 1 = 2 * ((p + 1) / 2) := by omega
      rw [hdouble] at hd
      have hqd := ((prime q hq).1.dvd_mul.mp hd).resolve_left
        (fun h => (prime q hq).2 ((Nat.prime_dvd_prime_iff_eq (prime q hq).1 Nat.prime_two).mp h))
      have hqe := (Nat.prime_dvd_prime_iff_eq (prime q hq).1 he).mp hqd
      have hqt := (prime q hq).1.two_le
      have hpred : p - 1 = 2 * (q - 1) := by omega
      have hnz : q - 1 ≠ 0 := by omega
      rw [hpred, Nat.factorization_mul (by decide) hnz, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
      have hm := Nat.mul_le_mul_right (A + 1) (card_le_card hsub)
      simp only [List.length_cons]
      omega
    · have hstrict : E.filter (· ≤ q) ⊂ E.filter (· ≤ p) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
        intro h
        have hm : p ∈ E.filter (· ≤ p) := mem_filter.mpr ⟨exc p hp he, le_rfl⟩
        rw [← h] at hm
        exact (Nat.not_le_of_gt hlt) (mem_filter.mp hm).2
      have hm := Nat.mul_le_mul_right (A + 1) (Finset.card_lt_card hstrict)
      rw [Nat.succ_mul] at hm
      have hv := cap q hq
      simp only [List.length_cons]
      omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨B * (A + 1) + A + 1, ?_⟩
  intro n S hn _ _ _ l hs hc
  cases l with
  | nil => simp
  | cons p l =>
    let E := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      ¬ ((p + 1) / 2).Prime)
    have cap : ∀ x ∈ S, (x - 1).factorization 2 ≤ A := by
      intro x hx
      obtain ⟨hx, h2, h1⟩ := mem_filter.mp hx
      exact ha n hn x hx h2 h1
    have bound := chain_bound A S E (fun x hx =>
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
      cap (fun x hx he => mem_filter.mpr ⟨(mem_filter.mp hx).1,
        (mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2, he⟩) p l hs hc
    have hm := Nat.mul_le_mul_right (A + 1)
      ((card_le_card (filter_subset (· ≤ p) E)).trans (hb n hn))
    have hv := cap p (hs p (by simp))
    simp only [List.length_cons]
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R3
