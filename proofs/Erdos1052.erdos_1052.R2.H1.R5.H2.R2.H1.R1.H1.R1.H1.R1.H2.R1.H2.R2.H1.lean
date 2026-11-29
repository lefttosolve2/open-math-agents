import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-! Bound the number of prime divisors by counting factors of two in the unitary sum. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  classical
  intro n hn
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hbal : ∏ p ∈ n.primeFactors, f p = 2 * n := by
    obtain ⟨_, h⟩ := sum_udiv_of_isUnitaryPerfect hn
    exact (sum_udiv_eq_prod hn.2.ne').symm.trans h
  have hv := congrArg (fun m : ℕ => m.factorization 2) hbal
  change (∏ p ∈ n.primeFactors, f p).factorization 2 = (2 * n).factorization 2 at hv
  rw [Nat.factorization_prod (fun p _ => by dsimp [f]; omega),
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hv
  have bound : (n.primeFactors.erase 2).card ≤ 1 + n.factorization 2 := calc
    _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (f p).factorization 2 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hne).pow
        (n := n.factorization p)
      apply Nat.Prime.factorization_pos_of_dvd Nat.prime_two
      · dsimp [f]; omega
      · exact ⟨k + 1, by dsimp [f]; omega⟩
    _ ≤ ∑ p ∈ n.primeFactors, (f p).factorization 2 :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = _ := hv
  by_cases h : 2 ∈ n.primeFactors
  · rw [Finset.card_erase_of_mem h] at bound
    omega
  · rw [Finset.erase_eq_of_notMem h] at bound
    omega
