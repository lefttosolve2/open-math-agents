import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R2_H1_R1

open Finset

def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ T ⊆ S, (∏ p ∈ T, (p + 1)) ∣ 2 * n →
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q) → 
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p + 1 ∣ q + 1 ∨ q + 1 ∣ p + 1) → 
      (∀ p ∈ T, ∀ q : ℕ, q.Prime → q ∣ p + 1 → q = 2) →
      (T.image (fun p => (p + 1).factorization 2)).card ≤ L

def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ T ⊆ S, (∏ p ∈ T, (p + 1)) ∣ 2 * n →
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q) → 
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p + 1 ∣ q + 1 ∨ q + 1 ∣ p + 1) → 
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ∀ p ∈ T, q ∣ p + 1) →
      (T.image (fun p => (p + 1).factorization 2)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R2.H1 := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  intro n S hn hp hs hm T hT hd hc hchain
  let v := fun p : ℕ => (p + 1).factorization 2
  let P := fun p : ℕ => ∀ q : ℕ, q.Prime → q ∣ p + 1 → q = 2
  let A := T.filter P
  let B := T.filter fun p => ¬ P p
  have boundA : (A.image v).card ≤ a := by
    have sub : A ⊆ T := filter_subset _ _
    have d := prod_dvd_prod_of_subset A T (fun p => p + 1) sub
    exact ha n hn hp hs hm A (sub.trans hT) (d.trans hd) (hc.of_dvd_left d)
      (fun p h q k => hchain p (sub h) q (sub k)) (fun p h => (mem_filter.mp h).2)
  have boundB : (B.image v).card ≤ b := by
    by_cases ne : B.Nonempty
    · let m := B.min' ne
      have mem : m ∈ B := B.min'_mem ne
      have bad : ¬ P m := (mem_filter.mp mem).2
      change ¬ ∀ q : ℕ, q.Prime → q ∣ m + 1 → q = 2 at bad
      push_neg at bad
      obtain ⟨q, hq, dq, nq⟩ := bad
      have sub : B ⊆ T := filter_subset _ _
      have d := prod_dvd_prod_of_subset B T (fun p => p + 1) sub
      apply hb n hn hp hs hm B (sub.trans hT) (d.trans hd) (hc.of_dvd_left d)
        (fun p h r k => hchain p (sub h) r (sub k))
      refine ⟨q, hq, nq, ?_⟩
      intro r hr
      by_cases eq : m = r
      · simpa [← eq] using dq
      rcases hchain m (sub mem) r (sub hr) eq with h | h
      · exact dq.trans h
      · have le : m ≤ r := B.min'_le r hr
        have rev := Nat.le_of_dvd (Nat.succ_pos m) h
        omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have split : T = A ∪ B := by
    ext p
    simp [A, B]
    tauto
  change (T.image v).card ≤ a + b
  rw [split, image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add boundA boundB)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R2_H1_R1
