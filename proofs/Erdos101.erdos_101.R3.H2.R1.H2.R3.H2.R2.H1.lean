import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2
-- Credit: @gitcommit90
-- H1 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     12 * A.card ≤ S.card * S.card - S.card

-- Each 4-point line carries 12 ordered pairs of distinct points, and two distinct points lie on one line.
namespace FourLines

lemma span_eq {p q x y : EuclideanSpace ℝ (Fin 2)} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : affineSpan ℝ {p, q} = L) (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    affineSpan ℝ {x, y} = L := by
  subst hL
  have hc : Collinear ℝ ({x, y, p, q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_insert_of_mem_affineSpan_pair hx hy
  rw [hc.affineSpan_eq_of_ne (by simp) (by simp) hxy]
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  · apply affineSpan_mono
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto

theorem card12 (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hA : ∀ L ∈ A, L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    12 * A.card ≤ S.card * S.card - S.card := by
  classical
  have hcard : ∀ L ∈ A, ((S.filter (fun x => x ∈ L)).offDiag).card = 12 := by
    intro L hL
    obtain ⟨_, hc⟩ := hA L hL
    have hset : ((S.filter (fun x => x ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ S := by
      ext z
      simp [and_comm]
    have h4 : (S.filter (fun x => x ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hset]
      exact hc
    rw [Finset.offDiag_card, h4]
  have hdisj : (A : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun L => (S.filter (fun x => x ∈ L)).offDiag) := by
    intro L hL L' hL' hne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    obtain ⟨⟨p, _, q, _, _, e⟩, _⟩ := hA L hL
    obtain ⟨⟨p', _, q', _, _, e'⟩, _⟩ := hA L' hL'
    exact hne ((span_eq e h1.1.2 h1.2.1.2 h1.2.2).symm.trans (span_eq e' h2.1.2 h2.2.1.2 h2.2.2))
  have hsub : A.biUnion (fun L => (S.filter (fun x => x ∈ L)).offDiag) ⊆ S.offDiag := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨L, _, he⟩ := he
    simp only [Finset.mem_offDiag, Finset.mem_filter] at he
    exact Finset.mem_offDiag.mpr ⟨he.1.1, he.2.1.1, he.2.2⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at h
  omega

end FourLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2.H1 := by
  intro S A hA
  exact FourLines.card12 S A hA
