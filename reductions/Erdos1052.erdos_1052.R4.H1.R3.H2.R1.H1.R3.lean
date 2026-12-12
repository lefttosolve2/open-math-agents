import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1

/-! Partition the contributing primes by the odd part of their successor. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R3

/-- Bound the number of distinct odd parts of contributing prime successors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).image
      (fun p => (p + 1) / 2 ^ padicValNat 2 (p + 1))).card ≤ A

/-- Along any one progression of successors d times powers of two,
bound the number of contributing primes belonging to the same number. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ d : ℕ,
    (n.primeFactors.filter (fun p => (p % 3 = 2 ∧ Odd (n.factorization p)) ∧
      (p + 1) / 2 ^ padicValNat 2 (p + 1) = d)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  let f := fun p : ℕ => (p + 1) / 2 ^ padicValNat 2 (p + 1)
  change S.card ≤ A * B
  calc
    S.card = ∑ d ∈ S.image f, (S.filter (fun p => f p = d)).card := by
      exact Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _d ∈ S.image f, B := by
      apply Finset.sum_le_sum
      intro d _
      simpa only [S, f, Finset.filter_filter] using hB n hn d
    _ = (S.image f).card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B (hA n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R3
