import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Cover the shifts other than the pure power of two by boundedly many odd primes. -/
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
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ (p + 1 ∣ q + 1)) →
      ∀ e : ℕ, (∀ p ∈ T, (p + 1).factorization 2 = e) →
      ∃ Q : Finset ℕ, Q.card ≤ L ∧ (∀ q ∈ Q, q.Prime ∧ q ≠ 2) ∧
        ∀ p ∈ T, p + 1 = 2 ^ e ∨ ∃ q ∈ Q, q ∣ p + 1

/-- Bound the incidence count at a single odd prime within the valuation class. -/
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
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ (p + 1 ∣ q + 1)) →
      ∀ e : ℕ, (∀ p ∈ T, (p + 1).factorization 2 = e) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → (T.filter (fun p => q ∣ p + 1)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨k, cover⟩ ⟨b, incidence⟩
  refine ⟨1 + k * b, ?_⟩
  intro n S hn hprod hsum hthree T hT hd hc ha e he
  obtain ⟨Q, hsize, hprime, hcover⟩ := cover n hn hprod hsum hthree T hT hd hc ha e he
  let F := fun q : ℕ => T.filter (fun p => q ∣ p + 1)
  have hsub : T ⊆ {2 ^ e - 1} ∪ Q.biUnion F := by
    intro p hp
    rcases hcover p hp with h | ⟨q, hq, hdiv⟩
    · exact mem_union_left _ (mem_singleton.mpr (by omega))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hp, hdiv⟩⟩)
  have hf (q : ℕ) (hq : q ∈ Q) : (F q).card ≤ b :=
    incidence n hn hprod hsum hthree T hT hd hc ha e he q (hprime q hq).1 (hprime q hq).2
  calc
    T.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ 1 + ∑ q ∈ Q, (F q).card := by
      rw [card_singleton]
      exact Nat.add_le_add_left (card_biUnion_le) _
    _ ≤ 1 + ∑ _q ∈ Q, b := Nat.add_le_add_left (sum_le_sum hf) _
    _ ≤ 1 + k * b := by simpa using Nat.add_le_add_left (Nat.mul_le_mul_right b hsize) 1

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
