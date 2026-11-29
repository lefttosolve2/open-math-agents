import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R2.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R2.H1.R1
-- Credit: @joffewilliam
-- Each four-point line through p uses three further points of S, and no further point is used
-- twice.

open EuclideanGeometry
open scoped Classical Affine

namespace OMA.ScoutStarThree

lemma eq_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  dsimp only [linesWithPointsFor] at hL
  obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := hL
  refine hab.symm.trans (Eq.symm ?_)
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hp) (by rw [hab]; exact hq) hpq

lemma four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter fun p => p ∈ L).card = 4 := by
  dsimp only [linesWithPointsFor] at hL
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  have h := hL.2
  rwa [e, Set.ncard_coe_finset] at h

end OMA.ScoutStarThree

open OMA.ScoutStarThree in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1.H1 := by
  intro S p A hp hA
  have hsum : ∑ L ∈ A, ((S.filter fun q => q ∈ L).erase p).card ≤ (S.erase p).card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro q hq
      obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
      exact Finset.mem_erase.2 ⟨hne, (Finset.mem_filter.1 hq).1⟩
    · intro L₁ h1 L₂ h2 hne
      refine Finset.disjoint_left.2 fun q hq1 hq2 => hne ?_
      obtain ⟨hqp, a⟩ := Finset.mem_erase.1 hq1
      obtain ⟨_, b⟩ := Finset.mem_erase.1 hq2
      exact (eq_line (hA L₁ h1).2 (hA L₁ h1).1 (Finset.mem_filter.1 a).2 hqp.symm).trans
        (eq_line (hA L₂ h2).2 (hA L₂ h2).1 (Finset.mem_filter.1 b).2 hqp.symm).symm
  have h3 : ∀ L ∈ A, ((S.filter fun q => q ∈ L).erase p).card = 3 := by
    intro L hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hp, (hA L hL).1⟩), four_pts (hA L hL).2]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hp] at hsum
  omega
