import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

-- four_points and line_through are lemmas of the root reduction Erdos101.erdos_101.R1 (an imported ancestor).
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)

theorem pairs {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  classical
  let T : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun q => q ∈ L)).offDiag
  have hT : ∀ L ∈ A, (T L).card = 12 := by
    intro L hL
    simp only [T]
    rw [Finset.offDiag_card, four_points (hA L hL)]
  have hdisj : ∀ L ∈ A, ∀ L' ∈ A, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    exact hne ((line_through (hA L hL) h1.1.2 h1.2.1.2 h1.2.2).symm.trans
      (line_through (hA L' hL') h2.1.2 h2.2.1.2 h2.2.2))
  have hsub : A.biUnion T ⊆ S.offDiag := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨L, _, hx⟩ := hx
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2.1.1, hx.2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at hcard
  rw [Nat.mul_comm]
  exact hcard

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3.H1 := by
  intro S A hA
  exact OMA.Fable.pairs hA
