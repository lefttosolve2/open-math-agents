import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R1

open EuclideanGeometry

namespace OMA

theorem line_unique (S : Set (EuclideanSpace ℝ (Fin 2))) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ linesWithPointsFor 4 S)
    (p q : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    L = line[ℝ, p, q] := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, -⟩ := hL
  have hc : Collinear ℝ ({p, q, a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  apply le_antisymm
  · apply affineSpan_pair_le_of_mem_of_mem
    · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
    · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
  · exact affineSpan_pair_le_of_mem_of_mem hp hq

theorem card4 (S : Finset (EuclideanSpace ℝ (Fin 2))) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    [DecidablePred fun x : EuclideanSpace ℝ (Fin 2) => x ∈ L] :
    (S.filter (fun x => x ∈ L)).card = 4 := by
  have h := hL.2
  rw [← Set.ncard_coe_finset, ← h]
  congr 1
  ext x
  simp [and_comm]

theorem h2 (S : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  classical
  have hd : ((A : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun L => (S.filter (fun x => x ∈ L)).offDiag)) := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    apply hne
    rw [Finset.mem_offDiag] at h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [line_unique _ L (hA L hL) x y h1.1.2 h1.2.1.2 h1.2.2,
      line_unique _ L' (hA L' hL') x y h2.1.2 h2.2.1.2 h2.2.2]
  have hc := Finset.card_biUnion hd
  have hs : ∑ L ∈ A, ((S.filter (fun x => x ∈ L)).offDiag).card = 12 * A.card := by
    rw [Finset.sum_congr rfl (fun L hL => by
      rw [Finset.offDiag_card, card4 S L (hA L hL)])]
    simp [mul_comm]
  have hsub : A.biUnion (fun L => (S.filter (fun x => x ∈ L)).offDiag) ⊆ S.offDiag := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨L, -, hz⟩ := hz
    rw [Finset.mem_offDiag] at hz ⊢
    simp only [Finset.mem_filter] at hz
    exact ⟨hz.1.1, hz.2.1.1, hz.2.2⟩
  have hle := Finset.card_le_card hsub
  rw [hc, hs, Finset.offDiag_card] at hle
  rw [Nat.mul_sub_one]
  exact hle

end OMA

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R1.H2 := by
  intro S A hA
  exact OMA.h2 S A hA
