import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R2.H2.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R2.H2.R1
-- Credit: @Lexovian

open Classical in
private lemma filter_card_four (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_setOf_eq] at hL
  obtain ⟨_, h⟩ := hL
  have hset : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))) =
      ((S.filter (fun p => p ∈ L) : Finset _) : Set _) := by
    ext p
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset] at h
  exact h

open Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R1.H3 := by
  intro S _ A hA
  have h1 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    convert filter_card_four S L (hA L hL)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
