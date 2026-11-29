import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ C →
    n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q} →
    n ≤ N

def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    C < S.card → C < q → k ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  rintro finiteLength ⟨C, large⟩
  obtain ⟨N, cap⟩ := finiteLength C
  refine ⟨C, Finset.range (max C N + 1), ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv p hp hm hd hu heavy
  apply Finset.mem_range.mpr
  by_cases small : (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)).card ≤ C
  · have member : q ∈ n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1) := by
      rw [hr]
      simp
    have qle := Nat.le_of_mem_primeFactors (Finset.mem_filter.mp member).1
    have nle := cap n q hn small hr
    exact Nat.lt_succ_of_le (qle.trans (nle.trans (le_max_right _ _)))
  by_cases bounded : q ≤ C
  · exact Nat.lt_succ_of_le (bounded.trans (le_max_left _ _))
  have kle := large n q hn hs hr ha hq ho hk hx hy hv (lt_of_not_ge small) (lt_of_not_ge bounded)
  have term := Finset.single_le_sum (f := fun t : ℕ => (t + 1).factorization q)
    (fun i _ => Nat.zero_le _) hp
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1
