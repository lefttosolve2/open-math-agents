import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1_H3_R1

-- Only primes congruent to three modulo four at odd exponent can contribute extra twos.
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 < padicValNat 2 (p ^ e + 1) →
    p % 4 = 3 ∧ Odd e ∧ padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1)

-- A finite set covers the exceptional primes across the relevant unitary perfect numbers.
def H2 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ∀ p ∈ n.primeFactors, p % 4 = 3 → Odd (n.factorization p) → p ∈ S

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1.H3 := by
  rintro hval ⟨S, hS⟩
  refine ⟨max 1 (S.sup fun p => padicValNat 2 (p + 1)), ?_⟩
  intro n hn ha p hp
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
  by_cases h : 1 < padicValNat 2 (p ^ n.factorization p + 1)
  · obtain ⟨hr, ho, he⟩ := hval p _ (Nat.prime_of_mem_primeFactors hmem) hne h
    rw [he]
    exact le_trans (Finset.le_sup (f := fun q => padicValNat 2 (q + 1))
      (hS n hn ha p hmem hr ho)) (le_max_right ..)
  · exact le_trans (le_of_not_gt h) (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1_H3_R1
