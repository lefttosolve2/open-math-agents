import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R3

/-- Bound the length of a doubling sequence of simple prime divisors. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ T : Finset ℕ,
    (∀ p ∈ T, p ∈ n.primeFactors ∧ n.factorization p = 1) →
    (∀ p ∈ T, ∀ q ∈ T, p < q → 2 * p ≤ q) → T.card ≤ L

/-- Representatives of alternate occupied dyadic bands give a doubling
sequence meeting at least half of the occupied bands. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, ∃ T ⊆ S,
    (∀ p ∈ T, ∀ q ∈ T, p < q → 2 * p ≤ q) ∧
    (S.image Nat.log2).card ≤ 2 * T.card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3.H1 := by
  rintro ⟨L, bound⟩ pack
  refine ⟨2 * L, ?_⟩
  intro n hn
  obtain ⟨T, sub, sep, size⟩ := pack (n.primeFactors.filter (fun p => n.factorization p = 1))
  exact size.trans (Nat.mul_le_mul_left 2 (bound n hn T
    (fun _ hp => Finset.mem_filter.mp (sub hp)) sep))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R3
