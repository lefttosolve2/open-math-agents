import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R3

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1

open scoped Pointwise

/-- Count unordered pairs, including the diagonal. This follows from
`Erdos30.erdos_30.variants.distinct_sums_card`. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, IsSidon (A : Set ℕ) →
    (A + A).card = A.card * (A.card + 1) / 2

/-- Bound the occupied sums in the interval [2,2N] by one quarter
of its length up to a linear error in the number of marks. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
    IsSidon (A : Set ℕ) → 2 * (A + A).card ≤ N + D * A.card

/-- Construct a Sidon set of k marks with a linear allowance beyond k². -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 (k * k + B * k) ∧ IsSidon (A : Set ℕ) ∧ A.card = k

theorem main : H1 → H2 → H3 → OMA.R_Erdos30_erdos_30_variants_O_one_R3.H2 := by
  rintro count ⟨D, bound⟩ ⟨B, build⟩
  refine ⟨D + B, fun N => ?_⟩
  constructor
  · unfold Erdos30.h Finset.maxSidonSubsetCard
    apply Finset.sup_le
    intro A hA
    obtain ⟨ha, hs⟩ := Finset.mem_filter.mp hA
    have hu := bound N A (Finset.mem_powerset.mp ha) hs
    rw [count A hs] at hu
    by_cases hz : A.card = 0
    · omega
    have hsq : A.card * A.card ≤ N + D * A.card := by
      rw [Nat.mul_add, Nat.mul_one] at hu
      omega
    by_cases hd : A.card ≤ D
    · omega
    have ht : (A.card - D) * (A.card - D) ≤ N := by
      calc
        _ ≤ A.card * (A.card - D) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ ≤ N := by rw [Nat.mul_sub, Nat.mul_comm A.card D]; omega
    have := Nat.le_sqrt.mpr ht
    omega
  · let k := Nat.sqrt N - B
    obtain ⟨A, ha, hs, hc⟩ := build k
    have fit : k * k + B * k ≤ N := by
      by_cases hb : B ≤ Nat.sqrt N
      · rw [← Nat.add_mul, show k + B = Nat.sqrt N from Nat.sub_add_cancel hb]
        exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.sqrt_le N)
      · simp [k, Nat.sub_eq_zero_of_le (le_of_not_ge hb)]
    have hk : k ≤ Erdos30.h N := by
      rw [← hc]
      unfold Erdos30.h Finset.maxSidonSubsetCard
      apply Finset.le_sup (f := Finset.card)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (ha.trans (Finset.Icc_subset_Icc le_rfl fit)), hs⟩
    dsimp [k] at hk
    omega

end OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1
