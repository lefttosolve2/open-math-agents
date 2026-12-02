import OMAReductions.R_Erdos101_erdos_101_R62

-- Step Erdos101.erdos_101.R62.H1: hypothesis H1 of reduction Erdos101.erdos_101.R62
-- Credit: @ryanchard
-- The helper lemma lineMap_coord follows the same-named lemma used in other proofs/Erdos101.erdos_101.R5x.H1.lean files.

namespace OMA.P_Erdos101_R62_H1

lemma lineMap_coord (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma ext2 (P Q : EuclideanSpace ℝ (Fin 2)) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma dist_sq2 (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

end OMA.P_Erdos101_R62_H1

open OMA.P_Erdos101_R62_H1 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R62.H1 := by
  intro S B _hB A B₀ C hx
  simp only
  have ha2 := dist_sq2 B₀ C
  have hb2 := dist_sq2 C A
  have hc2 := dist_sq2 A B₀
  have ha0 : 0 ≤ dist B₀ C := dist_nonneg
  have hb0 : 0 ≤ dist C A := dist_nonneg
  have hc0 : 0 ≤ dist A B₀ := dist_nonneg
  set a := dist B₀ C with ha
  set b := dist C A with hb
  set c := dist A B₀ with hc
  have hapos : 0 < a := by
    rcases lt_or_eq_of_le ha0 with h | h
    · exact h
    · exfalso; apply hx
      have hz : (B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2 = 0 := by rw [← ha2, ← h]; ring
      have e0 : C 0 = B₀ 0 := by nlinarith [sq_nonneg (B₀ 0 - C 0), sq_nonneg (B₀ 1 - C 1)]
      have e1 : C 1 = B₀ 1 := by nlinarith [sq_nonneg (B₀ 0 - C 0), sq_nonneg (B₀ 1 - C 1)]
      rw [e0, e1]; ring
  have hbpos : 0 < b := by
    rcases lt_or_eq_of_le hb0 with h | h
    · exact h
    · exfalso; apply hx
      have hz : (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 = 0 := by rw [← hb2, ← h]; ring
      have e0 : C 0 = A 0 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
      have e1 : C 1 = A 1 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
      rw [e0, e1]; ring
  have hcpos : 0 < c := by
    rcases lt_or_eq_of_le hc0 with h | h
    · exact h
    · exfalso; apply hx
      have hz : (A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2 = 0 := by rw [← hc2, ← h]; ring
      have e0 : B₀ 0 = A 0 := by nlinarith [sq_nonneg (A 0 - B₀ 0), sq_nonneg (A 1 - B₀ 1)]
      have e1 : B₀ 1 = A 1 := by nlinarith [sq_nonneg (A 0 - B₀ 0), sq_nonneg (A 1 - B₀ 1)]
      rw [e0, e1]; ring
  have hX2 : 0 < ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 := by
    positivity
  have hlag : b ^ 2 * c ^ 2 =
      ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) ^ 2 +
        ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 := by
    rw [hb2, hc2]; ring
  have hbcP : -((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) < b * c := by
    nlinarith [mul_pos hbpos hcpos]
  have hasq : a ^ 2 = b ^ 2 + c ^ 2 -
      2 * ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) := by
    rw [ha2, hb2, hc2]; ring
  have hsq : a ^ 2 < (b + c) ^ 2 := by
    rw [hasq]
    linarith [hbcP, show (b + c) ^ 2 = b ^ 2 + c ^ 2 + 2 * (b * c) by ring]
  have htri : a < b + c := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hs : a + b + c ≠ 0 := by linarith
  have hbc : b + c ≠ 0 := by linarith
  have hca : c + a ≠ 0 := by linarith
  have hab : a + b ≠ 0 := by linarith
  have hbca : b + c - a ≠ 0 := by linarith
  have eI2 : AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c)) =
      AffineMap.lineMap B₀ (AffineMap.lineMap C A (a / (c + a))) ((c + a) / (a + b + c)) := by
    apply ext2
    · simp only [lineMap_coord]; field_simp; ring
    · simp only [lineMap_coord]; field_simp; ring
  have eI3 : AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c)) =
      AffineMap.lineMap C (AffineMap.lineMap A B₀ (b / (a + b))) ((a + b) / (a + b + c)) := by
    apply ext2
    · simp only [lineMap_coord]; field_simp; ring
    · simp only [lineMap_coord]; field_simp; ring
  refine ⟨htri, ?_, ?_, eI2, eI3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_left_lineMap, dist_lineMap_right, ← ha, Real.norm_eq_abs, Real.norm_eq_abs,
      show (1 : ℝ) - c / (b + c) = b / (b + c) by field_simp <;> ring,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    ring
  · have ht : (b + c) * (c / (b + c)) = c := by field_simp
    generalize c / (b + c) = t at ht ⊢
    simp only [lineMap_coord]
    linear_combination ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1) - b * c) * ht
      - b * (1 - t) * hc2 + c * t * hb2
  · simp only [lineMap_coord]; field_simp; ring
  · simp only [lineMap_coord]; field_simp; ring
  · simp only [lineMap_coord]; field_simp; ring
  · simp only [dist_left_lineMap, dist_right_lineMap, dist_lineMap_right, Real.norm_eq_abs]
    have key : (b + c) / (a + b + c) * (1 - (b + c) / (b + c - a)) =
        -((1 - (b + c) / (a + b + c)) * ((b + c) / (b + c - a))) := by
      field_simp; ring
    have e1 : ∀ x y d : ℝ, |x| * d * (|y| * d) = |x * y| * (d * d) := by
      intro x y d; rw [abs_mul]; ring
    rw [e1, e1, key, abs_neg]
  · intro L₁ _ L₂ _ L₃ _ hA hDA hB hDB hC hDC
    refine ⟨AffineMap.lineMap_mem _ hA hDA, ?_, ?_, AffineMap.lineMap_mem _ hA hDA⟩
    · rw [eI2]; exact AffineMap.lineMap_mem _ hB hDB
    · rw [eI3]; exact AffineMap.lineMap_mem _ hC hDC
