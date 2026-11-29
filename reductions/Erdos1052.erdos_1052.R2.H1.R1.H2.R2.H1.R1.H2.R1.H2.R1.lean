import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Finset

/-- The simple odd prime factors supplying a unit of `q`. -/
private def donors (S : Finset ℕ) (q : ℕ) : Finset ℕ :=
  S.filter fun p => q ∣ p + 1

/-- The repeated primes which are entirely supplied by at least two simple factors. -/
private def target (n : ℕ) : Finset ℕ :=
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  R.filter fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (donors S q).card ∧ (donors S q).card ≤ n.factorization q ∧
    n.factorization q = ∑ p ∈ donors S q, (p + 1).factorization q ∧
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧
      4 * q ≤ p₂ + 1

/-- Packets supplied by exactly two simple prime factors. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card →
    ((target n).filter fun q => (donors S q).card = 2).card ≤ K

/-- Packets supplied by at least three simple prime factors. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card →
    ((target n).filter fun q => 3 ≤ (donors S q).card).card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1.H2 := by
  rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
  refine ⟨K₁ + K₂, ?_⟩
  intro n hn
  dsimp only [target]
  intro hS
  let T := target n
  have h₁ : (T.filter fun q =>
      (donors (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1) q).card = 2).card ≤ K₁ :=
    hK₁ n hn hS
  have h₂ : (T.filter fun q =>
      (donors (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1) q).card ≥ 3).card ≤ K₂ :=
    hK₂ n hn hS
  let A := T.filter fun q =>
    (donors (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1) q).card = 2
  let B := T.filter fun q =>
    (donors (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1) q).card ≥ 3
  have hcover : T ⊆ A ∪ B := by
    intro q hq
    have hq' := mem_filter.mp hq
    have hd : 2 ≤ (donors
        (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1) q).card :=
      hq'.2.2.2.1
    rcases Nat.eq_or_lt_of_le hd with heq | hlt
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, heq.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq, hlt⟩)
  calc
    T.card ≤ (A ∪ B).card := card_le_card hcover
    _ ≤ A.card + B.card := card_union_le A B
    _ ≤ K₁ + K₂ := add_le_add h₁ h₂

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1
