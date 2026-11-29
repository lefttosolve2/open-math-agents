import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R2_H2_R1

open Finset

/-- A bounded set of odd primes meets every shift with nontrivial odd part. -/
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

/-- Bound the multiplicity of any one odd prime divisor among the shifts. -/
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

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨k, hk⟩ ⟨m, hm⟩
  refine ⟨k * m + 1, ?_⟩
  intro n S hn hp hs hthree T hT hd hc ha e he
  obtain ⟨Q, hQ, hprime, hcover⟩ := hk n hn hp hs hthree T hT hd hc ha e he
  let F := fun q : ℕ => T.filter (fun p => q ∣ p + 1)
  have hF : ∀ q ∈ Q, (F q).card ≤ m := fun q hq =>
    hm n hn hp hs hthree T hT hd hc ha e he q (hprime q hq).1 (hprime q hq).2
  have hsub : T ⊆ insert (2 ^ e - 1) (Q.biUnion F) := by
    intro p hpt
    rcases hcover p hpt with h | ⟨q, hq, hdiv⟩
    · exact mem_insert.mpr (Or.inl (by omega))
    · exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hpt, hdiv⟩⟩))
  calc
    T.card ≤ _ := card_le_card hsub
    _ ≤ (Q.biUnion F).card + 1 := card_insert_le _ _
    _ ≤ Q.card * m + 1 := Nat.add_le_add_right (card_biUnion_le_card_mul Q F m hF) 1
    _ ≤ k * m + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right m hQ) 1

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R2_H2_R1
