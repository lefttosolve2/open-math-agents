import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1

/-- Bound the number of distinct least prime divisors of the odd composite half-successors. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) → (∀ p ∈ l, p % 3 ≠ 2) →
      let factors := (l.filter (fun p => p % 4 = 1 ∧ ¬ Nat.Prime ((p + 1) / 2))).map (fun p => Nat.minFac ((p + 1) / 2))
      factors.toFinset.card ≤ D

/-- Bound the multiplicity with which any one least prime divisor occurs along the chain. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) → (∀ p ∈ l, p % 3 ≠ 2) →
      let factors := (l.filter (fun p => p % 4 = 1 ∧ ¬ Nat.Prime ((p + 1) / 2))).map (fun p => Nat.minFac ((p + 1) / 2))
      ∀ q ∈ factors.toFinset, factors.count q ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A * B, ?_⟩
  intro n S hn hp hsum hm l hs hc hres
  let factors := (l.filter (fun p => p % 4 = 1 ∧ ¬ Nat.Prime ((p + 1) / 2))).map (fun p => Nat.minFac ((p + 1) / 2))
  have distinctBound : factors.toFinset.card ≤ A := ha n hn hp hsum hm l hs hc hres
  have multiplicityBound : ∀ q ∈ factors.toFinset, factors.count q ≤ B :=
    hb n hn hp hsum hm l hs hc hres
  change (l.filter (fun p => decide (p % 4 = 1 ∧ ¬ Nat.Prime ((p + 1) / 2)))).length ≤ A * B
  calc
    _ = factors.length := (List.length_map ..).symm
    _ = ∑ q ∈ factors.toFinset, factors.count q := (List.sum_toFinset_count_eq_length factors).symm
    _ ≤ ∑ _q ∈ factors.toFinset, B := Finset.sum_le_sum multiplicityBound
    _ = factors.toFinset.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B distinctBound

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1
