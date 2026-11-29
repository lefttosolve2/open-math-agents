import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2

/-! Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2.H1.
Each line of `linesWithPointsFor 4 S` carries exactly 4 points of `S`, hence 12 ordered pairs of
distinct points of `S`; two distinct points span a unique line, so these sets of pairs are
disjoint, and all of them lie in `S.offDiag`, which has `|S|² - |S|` elements. -/

namespace OMA.P_Erdos101_R3_H2_R1_H2_R3_H2_R2_H1

open EuclideanGeometry

/-- A line through two distinct points of the plane is determined by any two of its points. -/
theorem line_eq_of_two {L L' : AffineSubspace ℝ ℝ²} {p q p' q' x y : ℝ²}
    (hL : L = line[ℝ, p, q]) (hL' : L' = line[ℝ, p', q']) (hxy : x ≠ y)
    (hx : x ∈ L) (hy : y ∈ L) (hx' : x ∈ L') (hy' : y ∈ L') : L = L' := by
  subst hL hL'
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy,
    ← affineSpan_pair_eq_of_mem_of_mem_of_ne hx' hy' hxy]

open Classical in
/-- Unpacking membership in `linesWithPointsFor 4`. -/
theorem mem_lines4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∃ p q : ℝ², L = line[ℝ, p, q]) ∧ (S.filter (fun x => x ∈ L)).card = 4 := by
  classical
  obtain ⟨⟨p, -, q, -, -, hpq⟩, hk⟩ := h
  refine ⟨⟨p, q, hpq.symm⟩, ?_⟩
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  convert hk using 2
  ext x
  simp [and_comm]

end OMA.P_Erdos101_R3_H2_R1_H2_R3_H2_R2_H1

open OMA.P_Erdos101_R3_H2_R1_H2_R3_H2_R2_H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2.H1 := by
  classical
  intro S A hA
  let T : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset _ :=
    fun L => (S.filter (fun x => x ∈ L)).offDiag
  have hcard : ∀ L ∈ A, (T L).card = 12 := by
    intro L hL
    simp only [T, Finset.offDiag_card]
    rw [(mem_lines4 (hA L hL)).2]
  have hdisj : (A : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint T := by
    intro L hL L' hL' hne
    refine Finset.disjoint_left.mpr fun z hz hz' => hne ?_
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at hz hz'
    obtain ⟨p, q, hpq⟩ := (mem_lines4 (hA L hL)).1
    obtain ⟨p', q', hpq'⟩ := (mem_lines4 (hA L' hL')).1
    exact line_eq_of_two hpq hpq' hz.2.2 hz.1.2 hz.2.1.2 hz'.1.2 hz'.2.1.2
  calc 12 * A.card = ∑ L ∈ A, (T L).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion T).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card
        (Finset.biUnion_subset.mpr fun L _ => Finset.offDiag_mono (Finset.filter_subset _ _))
    _ = S.card * S.card - S.card := Finset.offDiag_card S
