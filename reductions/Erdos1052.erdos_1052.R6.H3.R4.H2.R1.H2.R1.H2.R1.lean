import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1_H2_R1

/-! Uniform depth from a first-round count and incoming edges across cuts. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1_H2_R1_H2_R1

/-- Count odd primes that receive no edge from the power of two. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n) →
    Even (n.primeFactors.erase 2).card →
    ((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).card ≤ B

/-- Every nonempty set of odd factors receives a divisor edge from its complement. -/
def H2 : Prop :=
  ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n) →
    Even (n.primeFactors.erase 2).card →
    ∀ U : Finset ℕ, U ⊆ n.primeFactors.erase 2 → U.Nonempty →
      ∃ p ∈ n.primeFactors, p ∉ U ∧ ∃ q ∈ U, q ∈ (p ^ n.factorization p + 1).primeFactors

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1_H2_R1.H2 := by
  rintro ⟨B, hb⟩ cut
  refine ⟨B + 1, ?_⟩
  intro n hn he
  let A := n.primeFactors.erase 2
  let g := fun S : Finset ℕ => S ∪ S.biUnion (fun p => (p ^ n.factorization p + 1).primeFactors)
  let S := fun i : ℕ => g^[i] ({2} : Finset ℕ)
  have step (i : ℕ) : S (i+1) = g (S i) := Function.iterate_succ_apply' .. 
  have inc (i : ℕ) : S i ⊆ S (i+1) := by
    rw [step]
    exact Finset.subset_union_left
  have two (i : ℕ) : 2 ∈ S i := by
    induction i with
    | zero => simp [S]
    | succ i ih => exact inc i ih
  have bound (i : ℕ) : (A \ S (i+1)).card ≤ B - i := by
    induction i with
    | zero =>
      apply (Finset.card_le_card _).trans (hb n hn he)
      intro q hq
      obtain ⟨ha, hq⟩ := Finset.mem_sdiff.mp hq
      refine Finset.mem_sdiff.mpr ⟨ha, fun h => hq ?_⟩
      rw [step]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨2, two 0, h⟩)
    | succ i ih =>
      have sub : A \ S (i+1+1) ⊆ A \ S (i+1) := by
        intro x hx
        obtain ⟨ha, hnxt⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨ha, fun hs => hnxt (inc _ hs)⟩
      by_cases h : (A \ S (i+1)).Nonempty
      · obtain ⟨p, hp, hout, q, hq, hedge⟩ := cut n hn he _ Finset.sdiff_subset h
        have ps : p ∈ S (i+1) := by
          by_cases ht : p = 2
          · exact ht ▸ two _
          · by_contra hh
            exact hout (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ht, hp⟩, hh⟩)
        have qs : q ∈ S (i+1+1) := by
          rw [step]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, ps, hedge⟩)
        have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
          intro eqn
          exact (Finset.mem_sdiff.mp (eqn ▸ hq : q ∈ A \ S (i+1+1))).2 qs⟩)
        omega
      · have hz : A \ S (i+1+1) = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun ⟨x,hx⟩ => h ⟨x,sub hx⟩)
        simp [hz]
  have hz : A \ S (B+1) = ∅ := Finset.card_eq_zero.mp (by have := bound B; omega)
  exact Finset.sdiff_eq_empty_iff_subset.mp hz

end OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1_H2_R1_H2_R1
