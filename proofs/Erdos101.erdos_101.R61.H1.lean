import OMAReductions.R_Erdos101_erdos_101_R61
import Mathlib

-- Step Erdos101.erdos_101.R61.H1: hypothesis H1 of reduction Erdos101.erdos_101.R61
-- Credit: @ryanchard

open EuclideanGeometry


lemma r61_core (A B₀ C P₁ P₂ P₃ : ℝ²) (s : ℝ)
      (hs : s ^ 2 = 3)
      (h1 : 2 * P₁ 0 = B₀ 0 + C 0 - s * (C 1 - B₀ 1))
      (h2 : 2 * P₁ 1 = B₀ 1 + C 1 + s * (C 0 - B₀ 0))
      (h3 : 2 * P₂ 0 = C 0 + A 0 - s * (A 1 - C 1))
      (h4 : 2 * P₂ 1 = C 1 + A 1 + s * (A 0 - C 0))
      (h5 : 2 * P₃ 0 = A 0 + B₀ 0 - s * (B₀ 1 - A 1))
      (h6 : 2 * P₃ 1 = A 1 + B₀ 1 + s * (B₀ 0 - A 0)) :
      let N₁ := AffineMap.lineMap P₁ (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)
      let N₂ := AffineMap.lineMap P₂ (AffineMap.lineMap C A (1 / 2 : ℝ)) (2 / 3 : ℝ)
      let N₃ := AffineMap.lineMap P₃ (AffineMap.lineMap A B₀ (1 / 2 : ℝ)) (2 / 3 : ℝ)
      ((P₁ 0 - B₀ 0) ^ 2 + (P₁ 1 - B₀ 1) ^ 2 = (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 ∧
        (P₁ 0 - C 0) ^ 2 + (P₁ 1 - C 1) ^ 2 = (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2) ∧
      2 * ((P₁ 0 - A 0) ^ 2 + (P₁ 1 - A 1) ^ 2) =
        ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 +
          (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 +
          (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) -
        2 * s * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ∧
      ((P₁ 0 - A 0) ^ 2 + (P₁ 1 - A 1) ^ 2 = (P₂ 0 - B₀ 0) ^ 2 + (P₂ 1 - B₀ 1) ^ 2 ∧
        (P₂ 0 - B₀ 0) ^ 2 + (P₂ 1 - B₀ 1) ^ 2 = (P₃ 0 - C 0) ^ 2 + (P₃ 1 - C 1) ^ 2) ∧
      ((N₂ 0 - N₁ 0) ^ 2 + (N₂ 1 - N₁ 1) ^ 2 = (N₃ 0 - N₂ 0) ^ 2 + (N₃ 1 - N₂ 1) ^ 2 ∧
        (N₃ 0 - N₂ 0) ^ 2 + (N₃ 1 - N₂ 1) ^ 2 = (N₁ 0 - N₃ 0) ^ 2 + (N₁ 1 - N₃ 1) ^ 2) ∧
      (P₁ 0 - A 0) ^ 2 + (P₁ 1 - A 1) ^ 2 =
        3 * ((N₂ 0 - N₁ 0) ^ 2 + (N₂ 1 - N₁ 1) ^ 2) ∧
      AffineMap.lineMap N₁ (AffineMap.lineMap N₂ N₃ (1 / 2 : ℝ)) (2 / 3 : ℝ) =
        AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ) := by
  have e1 : P₁ 0 = (B₀ 0 + C 0 - s * (C 1 - B₀ 1)) / 2 := by linarith
  have e2 : P₁ 1 = (B₀ 1 + C 1 + s * (C 0 - B₀ 0)) / 2 := by linarith
  have e3 : P₂ 0 = (C 0 + A 0 - s * (A 1 - C 1)) / 2 := by linarith
  have e4 : P₂ 1 = (C 1 + A 1 + s * (A 0 - C 0)) / 2 := by linarith
  have e5 : P₃ 0 = (A 0 + B₀ 0 - s * (B₀ 1 - A 1)) / 2 := by linarith
  have e6 : P₃ 1 = (A 1 + B₀ 1 + s * (B₀ 0 - A 0)) / 2 := by linarith
  intro N₁ N₂ N₃
  have q : ∀ (X Y Z : ℝ²) (u : ℝ), (AffineMap.lineMap X (AffineMap.lineMap Y Z (1 / 2 : ℝ)) u) = X + u • ((Y + (1/2 : ℝ) • (Z - Y)) - X) := by
    intro X Y Z u; simp [AffineMap.lineMap_apply_module']; abel
  have c0 : ∀ (X Y Z : ℝ²) (u : ℝ), (AffineMap.lineMap X (AffineMap.lineMap Y Z (1 / 2 : ℝ)) u) 0 = X 0 + u * ((Y 0 + 1/2 * (Z 0 - Y 0)) - X 0) := by
    intro X Y Z u; rw [q]; simp
  have c1 : ∀ (X Y Z : ℝ²) (u : ℝ), (AffineMap.lineMap X (AffineMap.lineMap Y Z (1 / 2 : ℝ)) u) 1 = X 1 + u * ((Y 1 + 1/2 * (Z 1 - Y 1)) - X 1) := by
    intro X Y Z u; rw [q]; simp
  simp only [N₁, N₂, N₃, c0, c1]
  rw [e1, e2, e3, e4, e5, e6]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals try (ring_nf; rw [hs]; ring)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, c0, e1, e3, e5]
    ring
  · simp only [Fin.mk_one, Fin.isValue, c1, e2, e4, e6]
    ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R61.H1 := by
  intro S B _ A B₀ C P₁ P₂ P₃ s hs h1 h2 h3 h4 h5 h6
  exact r61_core A B₀ C P₁ P₂ P₃ s hs h1 h2 h3 h4 h5 h6
