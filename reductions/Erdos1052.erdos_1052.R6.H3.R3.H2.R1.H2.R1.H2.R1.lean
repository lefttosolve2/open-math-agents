import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H2_R1

/-! A uniform bound on the odd multiplier follows by bounding its prime divisors
and their multiplicities separately. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R6_H3_R3

/- Bound the prime divisors of the odd multiplier at fixed half-order. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ∀ q, (q ∈ (1 + 2 ^ n.factorization 2).primeFactors ∧
      q % 24 = 17 ∧ Odd ((1 + 2 ^ n.factorization 2).factorization q) ∧
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q) →
    orderOf (2 : ZMod q) = 2 * d →
    ∀ r ∈ (n.factorization 2 / d).primeFactors, r ≤ P

/- Bound the multiplicity of each fixed prime in that multiplier. -/
def H2 : Prop :=
  ∀ d r : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ∀ q, (q ∈ (1 + 2 ^ n.factorization 2).primeFactors ∧
      q % 24 = 17 ∧ Odd ((1 + 2 ^ n.factorization 2).factorization q) ∧
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q) →
    orderOf (2 : ZMod q) = 2 * d →
    (n.factorization 2 / d).factorization r ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H2_R1.H2 := by
  intro hs hv d
  obtain ⟨P, hP⟩ := hs d
  choose E hE using hv d
  let S := Finset.range (P + 1)
  refine ⟨∏ r ∈ S, max 1 (r ^ E r), ?_⟩
  intro n hn ha hf hm q hq ho
  let m := n.factorization 2 / d
  change m ≤ _
  by_cases hz : m = 0
  · simp [hz]
  have hsub : m.primeFactors ⊆ S := by
    intro r hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hP n hn ha hf hm q hq ho r hr))
  calc
    m = ∏ r ∈ m.primeFactors, r ^ m.factorization r :=
      (prod_primeFactors_pow_self hz).symm
    _ ≤ ∏ r ∈ m.primeFactors, max 1 (r ^ E r) := by
      apply Finset.prod_le_prod'
      intro r hr
      refine le_trans ?_ (le_max_right _ _)
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos
        (hE r n hn ha hf hm q hq ho)
    _ ≤ ∏ r ∈ S, max 1 (r ^ E r) := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro r hr hnot
      exact le_max_left _ _

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1_H2_R1_H2_R1
