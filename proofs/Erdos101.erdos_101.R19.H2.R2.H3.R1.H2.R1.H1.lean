import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H2_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

-- Only charge a deleted point if it lies on a four-point line through x.
-- In particular, we do not need a global bound for the other lines.
private lemma exceptions (S D : Finset ℝ²) (x : ℝ²) (hx : x ∉ D) :
    ∃ B : Finset ℝ², B.card ≤ 4 * D.card ∧
      ∀ y ∈ S, line[ℝ,x,y] ∈ linesWithPointsFor 4 (S : Set ℝ²) → y ∉ B →
        y ∈ S \ D ∧ line[ℝ,x,y] ∈ linesWithPointsFor 4 ((S \ D : Finset ℝ²) : Set ℝ²) := by
  classical
  let A := D.filter fun d => line[ℝ,x,d] ∈ linesWithPointsFor 4 (S : Set ℝ²)
  let F (d : ℝ²) := S.filter fun y => y ∈ line[ℝ,x,d]
  refine ⟨A.biUnion F,?_,?_⟩
  · have hc (d : ℝ²) (hd : d ∈ A) : (F d).card = 4 := by
      have h := (mem_filter.mp hd).2.2
      have eq : ((line[ℝ,x,d] : Set ℝ²) ∩ ↑S) = (F d : Set ℝ²) := by
        ext u
        simp [F, and_comm]
      rw [eq, Set.ncard_coe_finset] at h
      exact h
    calc
      _ ≤ ∑ d ∈ A, (F d).card := card_biUnion_le
      _ = ∑ _d ∈ A, 4 := sum_congr rfl hc
      _ = 4 * A.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
  intro y hy hr hgood
  have clear (d : ℝ²) (hd : d ∈ line[ℝ,x,y]) : d ∉ D := by
    intro hD
    have hne : x ≠ d := fun h => hx (h.symm ▸ hD)
    have eq : line[ℝ,x,d] = line[ℝ,x,y] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hd hne
    apply hgood
    refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hD,by rw [eq]; exact hr⟩,?_⟩
    exact mem_filter.mpr ⟨hy,by rw [eq]; exact right_mem_affineSpan_pair _ _ _⟩
  refine ⟨mem_sdiff.mpr ⟨hy,clear y (right_mem_affineSpan_pair _ _ _)⟩,?_,?_⟩
  · obtain ⟨a,ha,b,hb,hab,he⟩ := hr.1
    have ha' : a ∈ line[ℝ,x,y] := he ▸ left_mem_affineSpan_pair ℝ a b
    have hb' : b ∈ line[ℝ,x,y] := he ▸ right_mem_affineSpan_pair ℝ a b
    exact ⟨a,mem_sdiff.mpr ⟨ha,clear a ha'⟩,b,mem_sdiff.mpr ⟨hb,clear b hb'⟩,hab,he⟩
  · have eq : ((line[ℝ,x,y] : Set ℝ²) ∩ ↑(S \ D : Finset ℝ²)) =
        ((line[ℝ,x,y] : Set ℝ²) ∩ ↑S) := by
      ext w
      exact ⟨fun h => ⟨h.1,(mem_sdiff.mp h.2).1⟩,
        fun h => ⟨h.1,mem_sdiff.mpr ⟨h.2,clear w h.1⟩⟩⟩
    rw [eq]
    exact hr.2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H2_R1.H1 := by
  classical
  intro S D Q p _ _ hp hQ hlines
  let U := S \ D
  obtain ⟨B,hB,good⟩ := exceptions S D p hp
  have bound : Q.card ≤ (Q \ B).card + 5 * D.card := by
    have h : Q ⊆ (Q \ B) ∪ B := by
      intro q hq
      by_cases hb : q ∈ B
      · exact mem_union_right _ hb
      exact mem_union_left _ (mem_sdiff.mpr ⟨hq,hb⟩)
    have := (card_le_card h).trans (card_union_le _ _)
    omega
  have hv (z : ℝ²) (hz : z ∈ Q \ B) :=
    good z (hQ (mem_sdiff.mp hz).1) (hlines z (mem_sdiff.mp hz).1) (mem_sdiff.mp hz).2
  refine ⟨Q \ B,sdiff_subset,fun z hz => (hv z hz).1,bound,?_⟩
  intro z hz
  refine ⟨(hv z hz).2,?_⟩
  obtain ⟨C,hC,good'⟩ := exceptions S D z (mem_sdiff.mp (hv z hz).1).2
  let common (W : Finset ℝ²) := W.filter fun y =>
    line[ℝ,p,y] ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      line[ℝ,y,z] ∈ linesWithPointsFor 4 (W : Set ℝ²)
  have cover : common S ⊆ common U ∪ (B ∪ C) := by
    intro y hy
    by_cases h : y ∈ B ∪ C
    · exact mem_union_right _ h
    obtain ⟨hS,hp',hz'⟩ := mem_filter.mp hy
    obtain ⟨hu,hp''⟩ := good y hS hp' (fun hb => h (mem_union_left _ hb))
    rw [AffineSubspace.affineSpan_pair_comm] at hz'
    have hlast := (good' y hS hz' (fun hc => h (mem_union_right _ hc))).2
    exact mem_union_left _ (mem_filter.mpr ⟨hu,hp'',by
      rw [AffineSubspace.affineSpan_pair_comm]; exact hlast⟩)
  change (common S).card ≤ (common U).card + 9 * D.card
  have ht := (card_le_card cover).trans (card_union_le _ _)
  have hbc := card_union_le B C
  omega
