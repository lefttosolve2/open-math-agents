import OMAStatements.S_mo_236606

namespace OMA.P_mo_236606

open OMA.S_mo_236606 Matrix Polynomial

theorem solution :
    ∀ (m r : ℕ) (Q : Matrix (Index m r) (Index m r) ℝ) (a : Index m r → ℝ)
      (d₁ d₂ t : ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → (∀ i, 0 < a i) → d₁ < d₂ →
      (∀ i, t - d₁ - a i ≠ 0) →
      let A := Q * diagonal a * Qᵀ
      let D := fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
        (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ))
      let U := fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
      let W := Qᵀ * U
      let l := fun i => t - d₁ - a i
      (A + D).charpoly.eval t = (∏ i, l i) *
        det (1 - (d₂-d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W)) := by
  intro m r Q a d₁ d₂ t hQtQ hQQt _ _ hl
  dsimp only
  let A := Q * diagonal a * Qᵀ
  let D := fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
    (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ))
  let U := fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
  let W := Qᵀ * U
  let l : Index m r → ℝ := fun i => t - d₁ - a i
  have hchar : (A + D).charpoly.eval t = det (t • (1 : Matrix (Index m r) (Index m r) ℝ) - (A + D)) := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hD_eq : D = d₁ • (1 : Matrix (Index m r) (Index m r) ℝ) + (d₂ - d₁) • (U * Uᵀ) := by
    ext i j
    cases i with
    | inl p =>
      cases j with
      | inl q =>
        simp [D, U, Matrix.one_apply]
      | inr q =>
        simp [D, U]
    | inr p =>
      cases j with
      | inl q =>
        simp [D, U]
      | inr q =>
        by_cases hpq : p = q
        · subst hpq
          simp [D, U]
        · simp [D, U, Matrix.one_apply, hpq]
          intro h
          exact absurd h.symm hpq
  have hconj : Qᵀ * (t • (1 : Matrix (Index m r) (Index m r) ℝ) - (A + D)) * Q =
      diagonal l - (d₂ - d₁) • (W * Wᵀ) := by
    rw [hD_eq]
    have h1 : t • (1 : Matrix (Index m r) (Index m r) ℝ) -
        (A + (d₁ • (1 : Matrix (Index m r) (Index m r) ℝ) + (d₂ - d₁) • (U * Uᵀ))) =
        (t - d₁) • (1 : Matrix (Index m r) (Index m r) ℝ) - A - (d₂ - d₁) • (U * Uᵀ) := by
      ext i j; simp [sub_smul]; ring
    rw [h1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hI : Qᵀ * (1 : Matrix (Index m r) (Index m r) ℝ) * Q = 1 := by
      rw [Matrix.mul_one, hQtQ]
    have hA : Qᵀ * A * Q = diagonal a := by
      dsimp only [A]
      calc Qᵀ * (Q * diagonal a * Qᵀ) * Q
          = (Qᵀ * Q) * diagonal a * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
        _ = diagonal a := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
    have hW : Qᵀ * (U * Uᵀ) * Q = W * Wᵀ := by
      dsimp only [W]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [hI, hA, hW]
    have hdiag : (t - d₁) • (1 : Matrix (Index m r) (Index m r) ℝ) - diagonal a = diagonal l := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        smul_eq_mul, l]
      split_ifs <;> ring
    rw [hdiag]
  have hdet_conj : det (t • (1 : Matrix (Index m r) (Index m r) ℝ) - (A + D)) =
      det (diagonal l - (d₂ - d₁) • (W * Wᵀ)) := by
    have hdetQ : det Qᵀ * det Q = 1 := by
      rw [← Matrix.det_mul, hQtQ, Matrix.det_one]
    have hmul := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetQ, one_mul] at hmul
    exact hmul
  have hfac : diagonal l - (d₂ - d₁) • (W * Wᵀ) =
      diagonal l * (1 - (d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W) * Wᵀ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hinv : diagonal (fun i => l i * (l i)⁻¹) = 1 := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · exact mul_inv_cancel₀ (hl i)
      · rfl
    rw [hinv, Matrix.one_mul]
  rw [hchar, hdet_conj, hfac, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have hsub1 : (1 : Matrix (Index m r) (Index m r) ℝ) -
      (d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W) * Wᵀ =
      1 + (-(d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W)) * Wᵀ := by
    ext i j
    simp [Matrix.smul_mul]
    ring
  have hsub2 : (1 : Matrix (Fin r) (Fin r) ℝ) -
      (d₂ - d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W) =
      1 + Wᵀ * (-(d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W)) := by
    ext i j
    simp [Matrix.mul_smul, Matrix.mul_assoc]
    ring
  rw [hsub1, hsub2]
  exact Matrix.det_one_add_mul_comm _ _

end OMA.P_mo_236606

theorem OMA.solution : type_of% @OMA.S_mo_236606.main := OMA.P_mo_236606.solution
