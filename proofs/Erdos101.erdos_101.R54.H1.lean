import OMAReductions.R_Erdos101_erdos_101_R54

-- Step Erdos101.erdos_101.R54.H1: hypothesis H1 of reduction Erdos101.erdos_101.R54
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R54.H1 := by
  intro S B _ L _ p₀ p₁ p₂ p₃ r₁ r₂ hne hr h0 h3 hp1 hp2
  have hd : 0 < (p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2 := by
    by_contra hcon
    apply hne
    have a : p₃ 0 - p₀ 0 = 0 := by nlinarith [sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    have b : p₃ 1 - p₀ 1 = 0 := by nlinarith [sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith
  have hg : ∀ (t : ℝ) (i : Fin 2), (AffineMap.lineMap p₀ p₃ t : EuclideanSpace ℝ (Fin 2)) i = p₀ i + t * (p₃ i - p₀ i) := by
    intro t i
    rw [AffineMap.lineMap_apply]
    simp
    ring
  subst hp1 hp2
  intro g
  simp only [g, hg]
  refine ⟨AffineMap.lineMap_mem _ h0 h3, by ring, by ring, by ring, fun Q => ⟨by ring, ?_⟩⟩
  have hrr : 0 < (r₁ - r₂) ^ 2 := by nlinarith
  nlinarith [mul_pos hrr hd, mul_nonneg (sq_nonneg (r₁ + r₂ - 1)) hd.le]
