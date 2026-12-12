import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R1.H1.R2 of step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R2

/-- Bound the number of multiplicative orders represented among seed primes. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    ((2 ^ n.factorization 2 + 1).primeFactors.image (fun p => orderOf (2 : ZMod p))).card ≤ K

/-- Bound the number of seed primes in a single order class. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    ∀ d : ℕ, ((2 ^ n.factorization 2 + 1).primeFactors.filter (fun p => orderOf (2 : ZMod p) = d)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn he hs
  let S := (2 ^ n.factorization 2 + 1).primeFactors
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  calc
    S.card = ∑ d ∈ S.image f, (S.filter (fun p => f p = d)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      exact Finset.mem_image_of_mem f hp
    _ ≤ ∑ _d ∈ S.image f, B := Finset.sum_le_sum fun d _ => hB n hn he hs d
    _ = (S.image f).card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B (hA n hn he hs)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R2
