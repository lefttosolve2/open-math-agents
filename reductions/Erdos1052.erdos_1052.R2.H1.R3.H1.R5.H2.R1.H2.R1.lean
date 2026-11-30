import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R1_H2_R1

/-- Uniform multiplicity for matches of one cyclotomic index. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ (B : Finset ℕ) (f : ℕ → ℕ), Disjoint B (B.image f) →
    Set.InjOn f (B : Set ℕ) →
    (∀ p ∈ B, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      f p ∈ n.primeFactors ∧ f p ≠ 2 ∧ f p ∣ p ^ n.factorization p + 1 ∧
      orderOf (p : ZMod (f p)) = 2 * n.factorization p) → ∀ e : ℕ, (∀ p ∈ B, n.factorization p = e) → B.card ≤ K

/-- Uniform size of a matching with pairwise distinct source exponents. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ (B : Finset ℕ) (f : ℕ → ℕ), Disjoint B (B.image f) →
    Set.InjOn f (B : Set ℕ) →
    (∀ p ∈ B, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      f p ∈ n.primeFactors ∧ f p ≠ 2 ∧ f p ∣ p ^ n.factorization p + 1 ∧
      orderOf (p : ZMod (f p)) = 2 * n.factorization p) → Set.InjOn (fun p => n.factorization p) (B : Set ℕ) → B.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R1.H2 := by
  classical
  rintro ⟨M, multiplicity⟩ ⟨D, distinct⟩
  refine ⟨M * D, ?_⟩
  intro n hn four B f disj inj edges
  let v := fun p => n.factorization p
  have fibers : ∀ e ∈ B.image v, (B.filter (fun p => v p = e)).card ≤ M := by
    intro e _
    let C := B.filter (fun p => v p = e)
    have sub : C ⊆ B := Finset.filter_subset _ _
    exact multiplicity n hn four C f
      (disj.mono sub (Finset.image_subset_image sub)) (inj.mono sub)
      (fun p hp => edges p (sub hp)) e (fun _ hp => (Finset.mem_filter.mp hp).2)
  have surj : Set.SurjOn v (B : Set ℕ) (B.image v) := by
    rw [Finset.coe_image]
    exact Set.Subset.rfl
  obtain ⟨C, sub, uniqueExp, covers⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn _ _ surj
  have small := distinct n hn four C f
    (disj.mono sub (Finset.image_subset_image sub)) (inj.mono sub)
    (fun p hp => edges p (sub hp)) uniqueExp
  have count : (B.image v).card ≤ D := by
    rw [← covers, Finset.card_image_of_injOn uniqueExp]
    exact small
  exact (Finset.card_le_mul_card_image B M fibers).trans (Nat.mul_le_mul_left M count)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R1_H2_R1
