import OMAReductions.R_Erdos101_erdos_101_R59
import Mathlib

-- Step Erdos101.erdos_101.R59.H1: hypothesis H1 of reduction Erdos101.erdos_101.R59
-- Credit: @ryanchard

open EuclideanGeometry

lemma r59_coord (X Y : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap X Y t) i = X i + t * (Y i - X i) := by
  simp [AffineMap.lineMap_apply_module']
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R59.H1 := by
  refine ⟨?_, ?_⟩
  · intro A B₀ X M
    simp only [M, r59_coord]
    ring
  · intro S B _ L₁ _ L₂ _ L₃ _ M₁ _ M₂ _ M₃ _ A B₀ C H hB1 hC1 hC2 hA2 hA3 hB3
      hAM hHM1 hBM hHM2 hCM hHM3 h1 h2
    intro N m₁ m₂ m₃ n₁ n₂ n₃
    refine ⟨AffineMap.lineMap_mem _ hB1 hC1, AffineMap.lineMap_mem _ hC2 hA2,
      AffineMap.lineMap_mem _ hA3 hB3, AffineMap.lineMap_mem _ hAM hHM1,
      AffineMap.lineMap_mem _ hBM hHM2, AffineMap.lineMap_mem _ hCM hHM3, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · linear_combination -h1 - h2
    · linear_combination 2 * h2
    · linear_combination -2 * h1 - 2 * h2
    · simp only [N, m₁, m₃, r59_coord]
      linear_combination (1 / 4 : ℝ) * h2
    · simp only [N, m₂, m₃, r59_coord]
      linear_combination (-1 / 4 : ℝ) * h1
    · simp only [N, n₁, m₃, r59_coord]
      linear_combination (1 / 4 : ℝ) * h2
    · simp only [N, n₂, m₃, r59_coord]
      linear_combination (-1 / 4 : ℝ) * h1
    · simp only [N, n₃, m₃, r59_coord]
      ring
