import OMAReductions.R_Erdos101_erdos_101_R61

private lemma r61_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R61.H1 := by
  intro S B _ A B₀ C P₁ P₂ P₃ s hs hP10 hP11 hP20 hP21 hP30 hP31
  have eP10 : P₁ 0 = (B₀ 0 + C 0 - s * (C 1 - B₀ 1)) / 2 := by linarith
  have eP11 : P₁ 1 = (B₀ 1 + C 1 + s * (C 0 - B₀ 0)) / 2 := by linarith
  have eP20 : P₂ 0 = (C 0 + A 0 - s * (A 1 - C 1)) / 2 := by linarith
  have eP21 : P₂ 1 = (C 1 + A 1 + s * (A 0 - C 0)) / 2 := by linarith
  have eP30 : P₃ 0 = (A 0 + B₀ 0 - s * (B₀ 1 - A 1)) / 2 := by linarith
  have eP31 : P₃ 1 = (A 1 + B₀ 1 + s * (B₀ 0 - A 0)) / 2 := by linarith
  dsimp only
  set N₁ := AffineMap.lineMap P₁ (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)
  set N₂ := AffineMap.lineMap P₂ (AffineMap.lineMap C A (1 / 2 : ℝ)) (2 / 3 : ℝ)
  set N₃ := AffineMap.lineMap P₃ (AffineMap.lineMap A B₀ (1 / 2 : ℝ)) (2 / 3 : ℝ)
  have hN10 : N₁ 0 = (B₀ 0 + C 0) / 2 - s * (C 1 - B₀ 1) / 6 := by
    simp only [N₁, r61_lineMap_coord, eP10]; ring
  have hN11 : N₁ 1 = (B₀ 1 + C 1) / 2 + s * (C 0 - B₀ 0) / 6 := by
    simp only [N₁, r61_lineMap_coord, eP11]; ring
  have hN20 : N₂ 0 = (C 0 + A 0) / 2 - s * (A 1 - C 1) / 6 := by
    simp only [N₂, r61_lineMap_coord, eP20]; ring
  have hN21 : N₂ 1 = (C 1 + A 1) / 2 + s * (A 0 - C 0) / 6 := by
    simp only [N₂, r61_lineMap_coord, eP21]; ring
  have hN30 : N₃ 0 = (A 0 + B₀ 0) / 2 - s * (B₀ 1 - A 1) / 6 := by
    simp only [N₃, r61_lineMap_coord, eP30]; ring
  have hN31 : N₃ 1 = (A 1 + B₀ 1) / 2 + s * (B₀ 0 - A 0) / 6 := by
    simp only [N₃, r61_lineMap_coord, eP31]; ring
  have hL : 2 * ((P₁ 0 - A 0) ^ 2 + (P₁ 1 - A 1) ^ 2) =
      ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 +
        (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 +
        (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) -
      2 * s * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
    rw [eP10, eP11]
    linear_combination ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2) / 2 * hs
  have hL2 : 2 * ((P₂ 0 - B₀ 0) ^ 2 + (P₂ 1 - B₀ 1) ^ 2) =
      ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 +
        (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 +
        (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) -
      2 * s * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
    rw [eP20, eP21]
    linear_combination ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2) / 2 * hs
  have hL3 : 2 * ((P₃ 0 - C 0) ^ 2 + (P₃ 1 - C 1) ^ 2) =
      ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 +
        (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 +
        (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) -
      2 * s * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
    rw [eP30, eP31]
    linear_combination ((B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) / 2 * hs
  have hN12 : 6 * ((N₂ 0 - N₁ 0) ^ 2 + (N₂ 1 - N₁ 1) ^ 2) =
      ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 +
        (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 +
        (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) -
      2 * s * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
    rw [hN10, hN11, hN20, hN21]
    linear_combination (((A 0 + B₀ 0 - 2 * C 0) ^ 2 + (A 1 + B₀ 1 - 2 * C 1) ^ 2) / 6) * hs
  have hN23 : 6 * ((N₃ 0 - N₂ 0) ^ 2 + (N₃ 1 - N₂ 1) ^ 2) =
      ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 +
        (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 +
        (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) -
      2 * s * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
    rw [hN20, hN21, hN30, hN31]
    linear_combination (((B₀ 0 + C 0 - 2 * A 0) ^ 2 + (B₀ 1 + C 1 - 2 * A 1) ^ 2) / 6) * hs
  have hD31 : 6 * ((N₁ 0 - N₃ 0) ^ 2 + (N₁ 1 - N₃ 1) ^ 2) =
      ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 +
        (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 +
        (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) -
      2 * s * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
    rw [hN30, hN31, hN10, hN11]
    linear_combination (((C 0 + A 0 - 2 * B₀ 0) ^ 2 + (C 1 + A 1 - 2 * B₀ 1) ^ 2) / 6) * hs
  refine ⟨⟨?_, ?_⟩, hL, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  · rw [eP10, eP11]; linear_combination ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2) / 4 * hs
  · rw [eP10, eP11]; linear_combination ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2) / 4 * hs
  · have hc0 : (AffineMap.lineMap N₁ (AffineMap.lineMap N₂ N₃ (1 / 2 : ℝ)) (2 / 3 : ℝ)) 0 =
        (AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)) 0 := by
      simp only [r61_lineMap_coord, hN10, hN20, hN30]; ring
    have hc1 : (AffineMap.lineMap N₁ (AffineMap.lineMap N₂ N₃ (1 / 2 : ℝ)) (2 / 3 : ℝ)) 1 =
        (AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)) 1 := by
      simp only [r61_lineMap_coord, hN11, hN21, hN31]; ring
    ext i; fin_cases i
    · simpa using hc0
    · simpa using hc1
