import OMAReductions.R_Erdos101_erdos_101_R61
import Mathlib

namespace A8E101R61
open EuclideanGeometry

lemma lm_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = a i + r * (b i - a i) := by
  simp [AffineMap.lineMap_apply_module]
  ring

lemma pt_ext (X Y : ℝ²) (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem proof : OMA.R_Erdos101_erdos_101_R61.H1 := by
  intro S B _ A B₀ C P₁ P₂ P₃ s hs h1 h2 h3 h4 h5 h6
  have p10 : P₁ 0 = (B₀ 0 + C 0 - s * (C 1 - B₀ 1)) / 2 := by linarith
  have p11 : P₁ 1 = (B₀ 1 + C 1 + s * (C 0 - B₀ 0)) / 2 := by linarith
  have p20 : P₂ 0 = (C 0 + A 0 - s * (A 1 - C 1)) / 2 := by linarith
  have p21 : P₂ 1 = (C 1 + A 1 + s * (A 0 - C 0)) / 2 := by linarith
  have p30 : P₃ 0 = (A 0 + B₀ 0 - s * (B₀ 1 - A 1)) / 2 := by linarith
  have p31 : P₃ 1 = (A 1 + B₀ 1 + s * (B₀ 0 - A 0)) / 2 := by linarith
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [p10, p11]
    linear_combination ((B₀ 0) ^ 2 - 2 * B₀ 0 * C 0 + (B₀ 1) ^ 2 - 2 * B₀ 1 * C 1 + (C 0) ^ 2
      + (C 1) ^ 2) / 4 * hs
  · rw [p10, p11]
    linear_combination ((B₀ 0) ^ 2 - 2 * B₀ 0 * C 0 + (B₀ 1) ^ 2 - 2 * B₀ 1 * C 1 + (C 0) ^ 2
      + (C 1) ^ 2) / 4 * hs
  · rw [p10, p11]
    linear_combination ((B₀ 0) ^ 2 - 2 * B₀ 0 * C 0 + (B₀ 1) ^ 2 - 2 * B₀ 1 * C 1 + (C 0) ^ 2
      + (C 1) ^ 2) / 2 * hs
  · rw [p10, p11, p20, p21]
    linear_combination -((A 0) ^ 2 - 2 * A 0 * C 0 + (A 1) ^ 2 - 2 * A 1 * C 1 - (B₀ 0) ^ 2
      + 2 * B₀ 0 * C 0 - (B₀ 1) ^ 2 + 2 * B₀ 1 * C 1) / 4 * hs
  · rw [p20, p21, p30, p31]
    linear_combination (2 * A 0 * B₀ 0 - 2 * A 0 * C 0 + 2 * A 1 * B₀ 1 - 2 * A 1 * C 1
      - (B₀ 0) ^ 2 - (B₀ 1) ^ 2 + (C 0) ^ 2 + (C 1) ^ 2) / 4 * hs
  · simp only [lm_coord, p10, p11, p20, p21, p30, p31]
    linear_combination -((A 0) ^ 2 - 2 * A 0 * B₀ 0 + (A 1) ^ 2 - 2 * A 1 * B₀ 1
      + 2 * B₀ 0 * C 0 + 2 * B₀ 1 * C 1 - (C 0) ^ 2 - (C 1) ^ 2) / 12 * hs
  · simp only [lm_coord, p10, p11, p20, p21, p30, p31]
    linear_combination ((A 0) ^ 2 - 2 * A 0 * C 0 + (A 1) ^ 2 - 2 * A 1 * C 1 - (B₀ 0) ^ 2
      + 2 * B₀ 0 * C 0 - (B₀ 1) ^ 2 + 2 * B₀ 1 * C 1) / 12 * hs
  · simp only [lm_coord, p10, p11, p20, p21, p30, p31]
    linear_combination -((A 0) ^ 2 + 2 * A 0 * B₀ 0 - 4 * A 0 * C 0 + (A 1) ^ 2
      + 2 * A 1 * B₀ 1 - 4 * A 1 * C 1 - 2 * (B₀ 0) ^ 2 + 2 * B₀ 0 * C 0 - 2 * (B₀ 1) ^ 2
      + 2 * B₀ 1 * C 1 + (C 0) ^ 2 + (C 1) ^ 2) / 12 * hs
  · apply pt_ext
    · simp only [lm_coord, p10, p11, p20, p21, p30, p31]
      ring
    · simp only [lm_coord, p10, p11, p20, p21, p30, p31]
      ring

end A8E101R61

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R61.H1 := A8E101R61.proof
