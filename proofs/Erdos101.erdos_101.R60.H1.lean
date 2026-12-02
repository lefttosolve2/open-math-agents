import OMAReductions.R_Erdos101_erdos_101_R60

-- Step Erdos101.erdos_101.R60.H1: hypothesis H1 of reduction Erdos101.erdos_101.R60
-- Credit: @ryanchard
-- The helper lemma lineMap_coord follows the same-named lemma used in other proofs/Erdos101.erdos_101.R5x.H1.lean files.

namespace OMA.P_Erdos101_R60_H1

lemma lineMap_coord (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma ext2 (P Q : EuclideanSpace ℝ (Fin 2)) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

end OMA.P_Erdos101_R60_H1

open OMA.P_Erdos101_R60_H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R60.H1 := by
  intro S B _hB L₁ _ L₂ _ L₃ _ A B₀ C
  simp only
  intro hA hM1 hB hM2 hC hM3
  have eG2 : AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)
      = AffineMap.lineMap B₀ (AffineMap.lineMap C A (1 / 2 : ℝ)) (2 / 3 : ℝ) := by
    apply ext2 <;> simp only [lineMap_coord] <;> ring
  have eG3 : AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)
      = AffineMap.lineMap C (AffineMap.lineMap A B₀ (1 / 2 : ℝ)) (2 / 3 : ℝ) := by
    apply ext2 <;> simp only [lineMap_coord] <;> ring
  refine ⟨AffineMap.lineMap_mem _ hA hM1, ?_, ?_, AffineMap.lineMap_mem _ hA hM1,
    AffineMap.lineMap_mem _ hB hM2, AffineMap.lineMap_mem _ hC hM3, eG2, eG3, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [eG2]; exact AffineMap.lineMap_mem _ hB hM2
  · rw [eG3]; exact AffineMap.lineMap_mem _ hC hM3
  · apply ext2 <;> simp only [lineMap_coord] <;> ring
  · apply ext2 <;> simp only [lineMap_coord] <;> ring
  · apply ext2 <;> simp only [lineMap_coord] <;> ring
  · apply ext2 <;> simp only [lineMap_coord] <;> ring
  · simp only [lineMap_coord]; ring
  · simp only [lineMap_coord]; ring
  · rw [dist_left_lineMap, dist_lineMap_right]
    norm_num
    ring
  · rw [dist_left_lineMap, dist_lineMap_right, dist_right_lineMap, dist_left_lineMap]
    norm_num
    ring
