import OMAStatements.S_arxiv_2208_12912

open OMA.S_arxiv_2208_12912 Matrix

private theorem dot_transform (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : Rᵀ * R = 1) (x y : Fin 3 → ℝ) :
    (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hR, one_mulVec]

private theorem triple_transform (R : Matrix (Fin 3) (Fin 3) ℝ) (hdet : R.det = 1)
    (u v w : Fin 3 → ℝ) :
    (R *ᵥ u) ⬝ᵥ ((R *ᵥ v) ⨯₃ (R *ᵥ w)) = u ⬝ᵥ (v ⨯₃ w) := by
  have hmat : Matrix.of ![R *ᵥ u, R *ᵥ v, R *ᵥ w] =
      Matrix.of ![u, v, w] * Rᵀ := by
    ext i j
    fin_cases i <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [triple_product_eq_det, triple_product_eq_det]
  change (Matrix.of ![R *ᵥ u, R *ᵥ v, R *ᵥ w]).det = (Matrix.of ![u, v, w]).det
  rw [hmat, det_mul, det_transpose, hdet, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12912.main := by
  intro R hR a _ θ v
  obtain ⟨hort, hdet⟩ := mem_specialOrthogonalGroup_iff.mp hR
  have hleft := (mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp hort
  have hright := (mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).mp hort
  have hs (z : Fin 3 → ℝ) : R *ᵥ (Rᵀ *ᵥ z) = z := by
    rw [mulVec_mulVec, hright, one_mulVec]
  have hc (x y : Fin 3 → ℝ) :
      (R *ᵥ x) ⨯₃ (R *ᵥ y) = R *ᵥ (x ⨯₃ y) := by
    ext i
    have h := (triple_transform R hdet (Rᵀ *ᵥ Pi.single i 1) x y).trans
      (dot_transform R hleft (Rᵀ *ᵥ Pi.single i 1) (x ⨯₃ y)).symm
    rw [hs] at h
    rw [dotProduct_comm _ ((R *ᵥ x) ⨯₃ (R *ᵥ y)),
      dotProduct_comm _ (R *ᵥ (x ⨯₃ y)), dotProduct_single_one, dotProduct_single_one] at h
    exact h
  have hr (x y : Fin 3 → ℝ) :
      rotate (R *ᵥ x) θ (R *ᵥ y) = R *ᵥ rotate x θ y := by
    simp only [rotate, mulVec_add, mulVec_smul, dot_transform R hleft, hc]
  simpa only [hs] using hr a (Rᵀ *ᵥ v)
