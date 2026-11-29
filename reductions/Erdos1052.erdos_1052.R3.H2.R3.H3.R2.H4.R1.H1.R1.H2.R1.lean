import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1_H2_R1

/-- Control the small primes of a common order using the unitary divisor sum equation. -/
def H1 : Prop :=
  ∃ C B : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    ∀ d : ℕ, (((2 ^ n.factorization 2 + 1).primeFactors.filter
      (fun p => orderOf (2 : ZMod p) = d)).filter (fun p => p ^ C < 2 ^ d)).card ≤ B

/-- Distinct large odd primes of a common order have product dividing the Mersenne number. -/
def H2 : Prop :=
  ∀ C d : ℕ, 0 < C → ∀ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ orderOf (2 : ZMod p) = d ∧ 2 ^ d ≤ p ^ C) →
    S.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1.H2 := by
  classical
  rintro ⟨C, B, hC, hB⟩ hlarge
  refine ⟨B + C, ?_⟩
  intro n hn he hs d
  let S := (2 ^ n.factorization 2 + 1).primeFactors.filter (fun p => orderOf (2 : ZMod p) = d)
  have small := hB n hn he hs d
  change (S.filter (fun p => p ^ C < 2 ^ d)).card ≤ B at small
  have large := hlarge C d hC (S.filter (fun p => ¬ p ^ C < 2 ^ d)) (by
    intro p hp
    obtain ⟨hpS, hsize⟩ := Finset.mem_filter.mp hp
    obtain ⟨hseed, hord⟩ := Finset.mem_filter.mp hpS
    exact ⟨Nat.prime_of_mem_primeFactors hseed, (Finset.mem_erase.mp (hs hseed)).1,
      hord, le_of_not_gt hsize⟩)
  change S.card ≤ B + C
  have partition := Finset.card_filter_add_card_filter_not (s := S) (fun p => p ^ C < 2 ^ d)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H1_R1_H2_R1
