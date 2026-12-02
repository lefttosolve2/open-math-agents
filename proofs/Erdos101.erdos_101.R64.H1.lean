import OMAReductions.R_Erdos101_erdos_101_R64

-- Step Erdos101.erdos_101.R64.H1: hypothesis H1 of reduction Erdos101.erdos_101.R64
-- Credit: @ryanchard
-- The helper lemma lineMap_coord follows the same-named lemma used in other proofs/Erdos101.erdos_101.R5x.H1.lean files.

namespace OMA.P_Erdos101_R64_H1

lemma lineMap_coord (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma ext2 (P Q : EuclideanSpace ℝ (Fin 2)) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

end OMA.P_Erdos101_R64_H1

open OMA.P_Erdos101_R64_H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R64.H1 := by
  intro S B _hB A B₀ r hr hr1
  have h1 : (1 + r) ≠ 0 := by linarith
  have h2 : (r - 1) ≠ 0 := sub_ne_zero.mpr hr1
  have h3 : (r ^ 2 - 1) ≠ 0 := by
    have : r ^ 2 - 1 = (r - 1) * (1 + r) := by ring
    rw [this]; exact mul_ne_zero h2 h1
  have h4 : (1 - r ^ 2) ≠ 0 := by
    intro h; apply h3; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ext2
    · simp only [lineMap_coord]; field_simp; ring
    · simp only [lineMap_coord]; field_simp; ring
  · rw [dist_left_lineMap, dist_right_lineMap, dist_left_lineMap, dist_right_lineMap]
    simp only [Real.norm_eq_abs]
    have key : r / (1 + r) * (1 - r / (r - 1)) = -((1 - r / (1 + r)) * (r / (r - 1))) := by
      field_simp; ring
    have e1 : |r / (1 + r)| * dist A B₀ * (|1 - r / (r - 1)| * dist A B₀)
        = |r / (1 + r) * (1 - r / (r - 1))| * (dist A B₀ * dist A B₀) := by
      rw [abs_mul]; ring
    have e2 : |1 - r / (1 + r)| * dist A B₀ * (|r / (r - 1)| * dist A B₀)
        = |(1 - r / (1 + r)) * (r / (r - 1))| * (dist A B₀ * dist A B₀) := by
      rw [abs_mul]; ring
    rw [e1, e2, key, abs_neg]
  · simp only [lineMap_coord]; field_simp; ring
  · intro X
    have hk : ((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 - r ^ 2 * ((X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2))
        = (1 - r ^ 2) *
          ((X 0 - (AffineMap.lineMap A B₀ (r / (1 + r))) 0) *
              (X 0 - (AffineMap.lineMap A B₀ (r / (r - 1))) 0) +
            (X 1 - (AffineMap.lineMap A B₀ (r / (1 + r))) 1) *
              (X 1 - (AffineMap.lineMap A B₀ (r / (r - 1))) 1)) := by
      simp only [lineMap_coord]; field_simp; ring
    have hm : ∀ P Q : EuclideanSpace ℝ (Fin 2),
        (X 0 - P 0) * (X 0 - Q 0) + (X 1 - P 1) * (X 1 - Q 1) = 0 ↔
        (X 0 - (AffineMap.lineMap P Q (1 / 2 : ℝ)) 0) ^ 2 +
            (X 1 - (AffineMap.lineMap P Q (1 / 2 : ℝ)) 1) ^ 2 =
          (P 0 - (AffineMap.lineMap P Q (1 / 2 : ℝ)) 0) ^ 2 +
            (P 1 - (AffineMap.lineMap P Q (1 / 2 : ℝ)) 1) ^ 2 := by
      intro P Q
      simp only [lineMap_coord]
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    have first : (X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 =
          r ^ 2 * ((X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2) ↔
        (X 0 - (AffineMap.lineMap A B₀ (r / (1 + r))) 0) *
              (X 0 - (AffineMap.lineMap A B₀ (r / (r - 1))) 0) +
            (X 1 - (AffineMap.lineMap A B₀ (r / (1 + r))) 1) *
              (X 1 - (AffineMap.lineMap A B₀ (r / (r - 1))) 1) = 0 := by
      rw [← sub_eq_zero, hk, mul_eq_zero]
      simp [h4]
    exact ⟨first, first.trans (hm _ _)⟩
  · intro L _ hA hB
    have hi : AffineMap.lineMap A B₀ (r / (1 + r)) ∈ L := AffineMap.lineMap_mem _ hA hB
    have he : AffineMap.lineMap A B₀ (r / (r - 1)) ∈ L := AffineMap.lineMap_mem _ hA hB
    exact ⟨hi, he, AffineMap.lineMap_mem _ hi he⟩
