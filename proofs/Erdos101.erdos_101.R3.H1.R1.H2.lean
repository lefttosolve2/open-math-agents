import OMAReductions.R_Erdos101_erdos_101_R3_H1_R1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H1_R1.H2 := by
  intro S A rich
  let points := fun L : AffineSubspace ℝ ℝ² => S.filter (· ∈ L)
  let pairs := fun L => (points L).offDiag
  have count L (h : L ∈ A) : (pairs L).card = 12 := by
    have coe : (points L : Set ℝ²) = (L : Set ℝ²) ∩ S := by ext; simp [points, and_comm]
    have four : (points L).card = 4 := by rw [← Set.ncard_coe_finset, coe]; exact (rich L h).2
    simp [pairs, offDiag_card, four]
  have unique L (h : L ∈ A) (x : ℝ² × ℝ²) (hx : x ∈ pairs L) :
      line[ℝ,x.1,x.2] = L := by
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hx
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := rich L h
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp' hq' hne
  have disjoint : (A : Set _).PairwiseDisjoint pairs := by
    intro L hL M hM hne
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ => hne ((unique L hL _ h₁).symm.trans (unique M hM _ h₂))
  have sub : A.biUnion pairs ⊆ S.offDiag := by
    intro x hx
    obtain ⟨L, _, h⟩ := mem_biUnion.mp hx
    obtain ⟨hp, hq, hn⟩ := mem_offDiag.mp h
    exact mem_offDiag.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hq).1, hn⟩
  have bound := card_le_card sub
  rw [card_biUnion disjoint, offDiag_card, sum_congr rfl count] at bound
  simpa [Nat.mul_sub, Nat.mul_comm] using bound
