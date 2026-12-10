import OMAStatements.S_mo_514052

-- Problem: A Laplacian interpretation of the Descartes quadratic form
-- Upstream: formal-conjectures statements/mo-514052.lean:0 (declaration OMA.S_mo_514052.main)
-- Credit: @joseantoniovegaruiz2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  open OMA.S_mo_514052 in
  intro x y r hr
  have hr0 : ∀ i, r i ≠ 0 := fun i => (hr i).ne'
  -- Lorentz lift of the circles
  set V : Mat := fun i j => ![x i / r i, y i / r i, (x i ^ 2 + y i ^ 2 - r i ^ 2 - 1) / (2 * r i),
    (x i ^ 2 + y i ^ 2 - r i ^ 2 + 1) / (2 * r i)] j with hV
  set J : Mat := diagonal ![1, 1, 1, -1] with hJ
  set w : Fin 4 → ℝ := ![0, 0, -1, -1] with hw
  have hW : weight x y r = V * J * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hJ, Matrix.mul_diagonal, transpose_apply, Fin.sum_univ_four]
    simp [hV, weight]
    field_simp
    ring
  have hk : curvature r = (V * J) *ᵥ w := by
    ext i
    simp only [mulVec, dotProduct, hJ, Matrix.mul_diagonal, Fin.sum_univ_four]
    simp [hV, hw, curvature]
    field_simp
    ring
  have hJJ : J * J = 1 := by
    rw [hJ, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hJt : Jᵀ = J := by rw [hJ, diagonal_transpose]
  have hwJw : w ⬝ᵥ (J *ᵥ w) = 0 := by
    simp [hw, hJ, dotProduct, mulVec, Fin.sum_univ_four, diagonal_apply]
  have key : ∀ (A B : Mat) (u : Fin 4 → ℝ),
      (A *ᵥ u) ⬝ᵥ (B *ᵥ (A *ᵥ u)) = u ⬝ᵥ ((Aᵀ * B * A) *ᵥ u) := by
    intro A B u
    simp only [dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply]
    ring
  -- the general identity: k ⬝ W⁻¹ k = 0 whenever W is invertible
  have part1 : (weight x y r).det ≠ 0 → curvature r ⬝ᵥ ((weight x y r)⁻¹ *ᵥ curvature r) = 0 := by
    intro hdet
    have hVdet : V.det ≠ 0 := by
      intro h0
      apply hdet
      rw [hW, det_mul, det_mul, h0]; simp
    have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hVdet
    have hinv : (V * J * Vᵀ)⁻¹ = (V⁻¹)ᵀ * J * V⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv]
      have : J⁻¹ = J := by
        rw [Matrix.inv_eq_left_inv hJJ]
      rw [this, Matrix.mul_assoc]
    rw [hk, hW, hinv, key]
    have hVV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hVu
    have hVVt : (V * J)ᵀ * ((V⁻¹)ᵀ * J * V⁻¹) * (V * J) = J := by
      rw [transpose_mul, hJt]
      have h2 : Vᵀ * (V⁻¹)ᵀ = 1 := by
        rw [← transpose_mul, hVV, transpose_one]
      calc J * Vᵀ * ((V⁻¹)ᵀ * J * V⁻¹) * (V * J)
          = J * (Vᵀ * (V⁻¹)ᵀ) * J * (V⁻¹ * V) * J := by simp only [Matrix.mul_assoc]
        _ = J := by rw [h2, hVV, Matrix.mul_one, Matrix.mul_one, hJJ, Matrix.one_mul]
    rw [hVVt, hwJw]
  refine ⟨?_, ?_⟩
  · intro hdet
    have hDL : degree (weight x y r) - laplacian (weight x y r) = weight x y r := by
      simp [laplacian]
    rw [hDL]
    exact part1 hdet
  · intro htan
    -- under external tangency the weight matrix is the shifted complete Laplacian M, with M * M = 4
    set M : Mat := completeLaplacian - (2 : ℝ) • (1 : Mat) with hM
    have hWM : weight x y r = M := by
      ext i j
      by_cases hij : i = j
      · subst hij; have hi := hr0 i; simp [hM, weight, completeLaplacian]; field_simp; norm_num
      · have hi := hr0 i; have hj := hr0 j
        simp [hM, weight, completeLaplacian, hij, htan i j hij]; field_simp; ring
    have hMM : M * M = (4 : ℝ) • (1 : Mat) := by
      ext i j
      simp only [hM, completeLaplacian, Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [completeLaplacian] <;> norm_num
    have hMdet : M.det ≠ 0 := by
      intro h0
      have := congrArg det hMM
      rw [det_mul, h0] at this
      norm_num [det_smul] at this
    have hMinv : M⁻¹ = (1 / 4 : ℝ) • M := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, hMM, smul_smul]; norm_num
    have h1 := part1 (by rw [hWM]; exact hMdet)
    rw [hWM, hMinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    have : (1 / 4 : ℝ) ≠ 0 := by norm_num
    simpa [this] using h1
