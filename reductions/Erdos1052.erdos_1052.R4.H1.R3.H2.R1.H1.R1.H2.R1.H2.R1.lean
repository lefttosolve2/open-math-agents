import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1

/-- Only deficient cores of abundancy above three halves require a rank bound. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ a b m : ℕ, 0 < a → 0 < b → 0 < m → Nat.Coprime m 6 →
    Erdos1052.IsUnitaryPerfect (2 ^ a * 3 ^ b * m) →
    3 * m < 2 * (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) →
    m.primeFactors.card ≤ K

/-- For bounded rank, deficient unitary abundancies are separated from two.
In a convergent sequence of tuples of prime powers of fixed length one can
pass to a subsequence on which each coordinate is constant or tends to
infinity. The limiting product of the constant factors bounds every
subsequence product from below. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ D : ℕ, ∀ m : ℕ, 0 < m → m.primeFactors.card ≤ K →
    let S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)
    S < 2 * m → m ≤ D * (2 * m - S)

/-- Removing the two exact prime powers from a perfect number leaves a
strictly deficient unitary divisor sum. -/
def H3 : Prop :=
  ∀ a b m : ℕ, 0 < a → 0 < b → 0 < m → Nat.Coprime m 6 →
    Erdos1052.IsUnitaryPerfect (2 ^ a * 3 ^ b * m) →
    (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) < 2 * m

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨K, rank⟩ separated deficient
  obtain ⟨D, gap⟩ := separated K
  refine ⟨max D 2, ?_⟩
  intro a b m ha hb hm hc hp
  let S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)
  change m ≤ max D 2 * (2 * m - S)
  by_cases h : 3 * m < 2 * S
  · exact (gap m hm (rank a b m ha hb hm hc hp h) (deficient a b m ha hb hm hc hp)).trans
      (Nat.mul_le_mul_right _ (le_max_left D 2))
  · exact le_trans (show m ≤ 2 * (2 * m - S) by omega)
      (Nat.mul_le_mul_right _ (le_max_right D 2))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1
