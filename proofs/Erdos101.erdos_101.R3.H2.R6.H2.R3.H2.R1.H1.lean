import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R3_H2_R1
import Mathlib
namespace OMAProof90579H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R3_H2_R1.H1 := by
  intro U p hp
  have fin : ∀ T : Finset ℝ², (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
    intro T
    refine ((T ×ˢ T).finite_toSet.image (fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2])).subset ?_
    rintro L ⟨⟨a, ha, b, hb, -, he⟩, -⟩
    exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hb⟩), he⟩
  have hsub : linesWithPointsFor 4 (U : Set ℝ²) ⊆
      linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²) ∪
      {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L} := by
    intro L hL
    by_cases hpL : p ∈ L
    · exact Or.inr ⟨hL, hpL⟩
    · left
      obtain ⟨⟨a, ha, b, hb, hab, he⟩, h4⟩ := hL
      have hne : ∀ x ∈ (L : Set ℝ²), x ≠ p := fun x hx h => hpL (h ▸ hx)
      have haL : a ∈ (L : Set ℝ²) := by
        rw [← he]; exact subset_affineSpan ℝ _ (by simp)
      have hbL : b ∈ (L : Set ℝ²) := by
        rw [← he]; exact subset_affineSpan ℝ _ (by simp)
      refine ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne a haL, Finset.mem_coe.mp ha⟩),
        b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne b hbL, Finset.mem_coe.mp hb⟩), hab, he⟩, ?_⟩
      have e : (L : Set ℝ²) ∩ ((U.erase p : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, hne x h1, h2⟩
      rw [e]; exact h4
  calc _ ≤ (linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²) ∪
        {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}).ncard :=
        Set.ncard_le_ncard hsub ((fin _).union ((fin U).subset (fun L hL => hL.1)))
    _ ≤ _ := Set.ncard_union_le _ _

end OMAProof90579H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R3_H2_R1.H1 := OMAProof90579H1.main
