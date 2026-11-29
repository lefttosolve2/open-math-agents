import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R2_H1_R1

/-- The order of q modulo r has one more factor of two than e. -/
def H1 : Prop :=
  ∀ r q e : ℕ, r.Prime → r ≠ 2 → 0 < e → r ∣ 1 + q ^ e →
    e.factorization 2 < (r - 1).factorization 2

/-- A repeated prime cannot simultaneously have arbitrarily large multiplicity
and lie arbitrarily deep in the progression one modulo powers of two. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r → r % 4 = 1 →
      min (n.factorization r) ((r - 1).factorization 2) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R2.H1 := by
  rintro hmod ⟨B, hB⟩
  refine ⟨B, fun n hn hs r hr hrep hcong => ?_⟩
  let S := (n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
    (fun q => r ∣ 1 + q ^ n.factorization q)
  let height := fun q => (n.factorization q).factorization 2
  change (S.image height).card ≤ B
  apply le_trans _ (hB n hn hs r hr hrep hcong)
  apply le_min
  · apply Finset.card_image_le.trans
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R2.count_le_valuation hn hr S
      ((Finset.filter_subset ..).trans (Finset.filter_subset ..))
      (fun q hq => (Finset.mem_filter.mp hq).2)
  · have hsub : S.image height ⊆ Finset.range ((r - 1).factorization 2) := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hq', hd⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_range.mpr (hmod r q _ (Nat.prime_of_mem_primeFactors
        (Finset.mem_erase.mp hr).2) (Finset.mem_erase.mp hr).1
        (by have := (Finset.mem_filter.mp hq').2.2.1; omega) hd)
    simpa using Finset.card_le_card hsub

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R2_H1_R1
