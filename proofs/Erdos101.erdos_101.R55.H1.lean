import OMAReductions.R_Erdos101_erdos_101_R55
import Mathlib

-- Step Erdos101.erdos_101.R55.H1: hypothesis H1 of reduction Erdos101.erdos_101.R55
-- Credit: @ryanchard

open EuclideanGeometry

lemma r55_coord (X Y : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap X Y t) i = X i + t * (Y i - X i) := by
  simp [AffineMap.lineMap_apply_module']
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R55.H1 := by
  intro S B _ L₁ _ L₂ _ A B₀ C D hA hC hB hD
  intro G₁ G₂ M₁ M₂ M₃ M₄
  have key : ((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) +
        ((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) +
        ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2) +
        ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) =
        ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2) +
          ((B₀ 0 - D 0) ^ 2 + (B₀ 1 - D 1) ^ 2) +
          4 * ((G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2) := by
    simp only [G₁, G₂, r55_coord]
    ring
  have hG₁ : G₁ ∈ L₁ := AffineMap.lineMap_mem _ hA hC
  have hG₂ : G₂ ∈ L₂ := AffineMap.lineMap_mem _ hB hD
  refine ⟨hG₁, hG₂, ?_, ?_, ?_, key, ?_⟩
  · ext i
    simp only [M₁, M₃, G₁, G₂, r55_coord]
    ring
  · ext i
    simp only [M₂, M₄, G₁, G₂, r55_coord]
    ring
  · simp only [M₁, M₂, M₄, r55_coord]
    ring
  · intro h
    have hz : (G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2 = 0 := by linarith
    have h0 : G₁ 0 - G₂ 0 = 0 := by nlinarith [sq_nonneg (G₁ 0 - G₂ 0), sq_nonneg (G₁ 1 - G₂ 1)]
    have h1 : G₁ 1 - G₂ 1 = 0 := by nlinarith [sq_nonneg (G₁ 0 - G₂ 0), sq_nonneg (G₁ 1 - G₂ 1)]
    have hE : G₁ = G₂ := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        linarith
      · simp only [Fin.mk_one, Fin.isValue]
        linarith
    refine ⟨hE, hG₁, ?_⟩
    rw [hE]
    exact hG₂
