import OMAReductions.R_Erdos101_erdos_101_R50

-- Step Erdos101.erdos_101.R50.H1: hypothesis H1 of reduction Erdos101.erdos_101.R50

lemma OMA.e101_coord (A B : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap A B r) i = (1 - r) * A i + r * B i := by
  rw [AffineMap.lineMap_apply_module]
  simp [smul_eq_mul]

lemma OMA.e101_uniq (b0 b1 c0 c1 x y : ℝ) (hD : b0 * c1 - b1 * c0 ≠ 0)
    (h0 : x * b0 + y * c0 = 0) (h1 : x * b1 + y * c1 = 0) : x = 0 ∧ y = 0 := by
  constructor
  · have : x * (b0 * c1 - b1 * c0) = 0 := by linear_combination c1 * h0 - c0 * h1
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hD
  · have : y * (b0 * c1 - b1 * c0) = 0 := by linear_combination b0 * h1 - b1 * h0
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hD

lemma OMA.e101_alg (u₁ u₂ u₃ r₁ r₂ r₃ : ℝ) (hu1 : u₁ ≠ 0) (hu2 : u₂ ≠ 0) (hu3 : u₃ ≠ 0)
    (e1 : u₁ * (1 - r₁) = 1 - u₂) (e2 : 1 - u₂ = u₃ * r₃)
    (e3 : u₁ * r₁ = u₂ * (1 - r₂)) (e4 : u₂ * (1 - r₂) = 1 - u₃) :
    u₁ + u₂ + u₃ = 2 ∧
        u₁ * r₂ * (1 - r₃) = (1 - u₁) * (r₂ * r₃ + (1 - r₂) * (1 - r₃)) ∧
        u₂ * r₃ * (1 - r₁) = (1 - u₂) * (r₃ * r₁ + (1 - r₃) * (1 - r₁)) ∧
        u₃ * r₁ * (1 - r₂) = (1 - u₃) * (r₁ * r₂ + (1 - r₁) * (1 - r₂)) := by
  have hs : u₁ = 2 - u₂ - u₃ := by linear_combination e1 + e3 + e4
  have hr3 : r₃ = (1 - u₂) / u₃ := by field_simp; linarith
  have hr2 : r₂ = (u₂ + u₃ - 1) / u₂ := by field_simp; linarith
  have hr1 : r₁ = (1 - u₃) / u₁ := by field_simp; linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · subst hr1 hr2 hr3 hs
    field_simp
    ring
  · subst hr1 hr2 hr3 hs
    field_simp
    ring
  · subst hr1 hr2 hr3 hs
    field_simp
    ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R50.H1 := by
  intro S B _ A B₀ C P hD hPA hPB hPC L₁ _ L₂ _ L₃ _ r₁ r₂ r₃ u₁ u₂ u₃ _ _ _ _ _ _ h1 h2 h3
  have hu1 : u₁ ≠ 0 := by
    rintro rfl
    rw [AffineMap.lineMap_apply_zero] at h1
    exact hPA h1.symm
  have hu2 : u₂ ≠ 0 := by
    rintro rfl
    rw [AffineMap.lineMap_apply_zero] at h2
    exact hPB h2.symm
  have hu3 : u₃ ≠ 0 := by
    rintro rfl
    rw [AffineMap.lineMap_apply_zero] at h3
    exact hPC h3.symm
  have c10 := congrArg (fun Q : EuclideanSpace ℝ (Fin 2) => Q 0) h1
  have c11 := congrArg (fun Q : EuclideanSpace ℝ (Fin 2) => Q 1) h1
  have c20 := congrArg (fun Q : EuclideanSpace ℝ (Fin 2) => Q 0) h2
  have c21 := congrArg (fun Q : EuclideanSpace ℝ (Fin 2) => Q 1) h2
  have c30 := congrArg (fun Q : EuclideanSpace ℝ (Fin 2) => Q 0) h3
  have c31 := congrArg (fun Q : EuclideanSpace ℝ (Fin 2) => Q 1) h3
  simp only [OMA.e101_coord] at c10 c11 c20 c21 c30 c31
  obtain ⟨x1, y1⟩ := OMA.e101_uniq (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1)
    (u₁ * (1 - r₁) - (1 - u₂)) (u₁ * r₁ - u₂ * (1 - r₂)) hD
    (by linear_combination c10 - c20) (by linear_combination c11 - c21)
  obtain ⟨x2, y2⟩ := OMA.e101_uniq (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1)
    ((1 - u₂) - u₃ * r₃) (u₂ * (1 - r₂) - (1 - u₃)) hD
    (by linear_combination c20 - c30) (by linear_combination c21 - c31)
  exact OMA.e101_alg u₁ u₂ u₃ r₁ r₂ r₃ hu1 hu2 hu3 (by linarith) (by linarith)
    (by linarith) (by linarith)
