import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Bound a multiplicatively separated family of contributing exponents.
def H1 : Prop :=
  ∃ K A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → A < n.factorization p →
    ∀ T : Finset ℕ,
      (∀ e ∈ T, ∃ q ∈ n.primeFactors, q ≠ p ∧ p ∣ 1 + q ^ e ∧
        K < e ∧ n.factorization q = e) →
      (∀ a ∈ T, ∀ b ∈ T, a < b → 4 * a ≤ b) → T.card ≤ A

-- Extract separated representatives from one of three classes of dyadic levels.
def H2 : Prop :=
  ∀ S : Finset ℕ, ∃ T ⊆ S,
    (∀ a ∈ T, ∀ b ∈ T, a < b → 4 * a ≤ b) ∧
    (S.image Nat.log2).card ≤ 3 * T.card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨K, A, hA⟩ pack
  refine ⟨K, 3 * A, ?_⟩
  intro n hn hf p hp hodd hmod hlarge
  let S := (n.primeFactors.filter (fun q =>
    (q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) ∧ K < n.factorization q)).image
      (fun q => n.factorization q)
  obtain ⟨T, hsub, hsep, hcard⟩ := pack S
  apply hcard.trans
  apply Nat.mul_le_mul_left
  apply hA n hn hf p hp hodd hmod (by omega) T _ hsep
  intro e he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hsub he)
  obtain ⟨hm, ⟨hne, hd⟩, hk⟩ := Finset.mem_filter.mp hq
  exact ⟨q, hm, hne, hd, hk, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
