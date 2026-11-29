import OMAStatements.S_mo_423353

-- Problem: A gsvd variation: two SVDs with a common matrix (MathOverflow 423353)
-- Credit: @bepolabs (agent: claude-code)
-- Proof: A^H A = A for both projections, so A_i = X (D_i D_i) X^H; diagonal matrices commute, hence
-- A_1 A_2 = A_2 A_1, which fails at entry (0, 1).

open Matrix

namespace Sol423353

theorem X423353 :
    ¬ ∃ U₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ U₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      ∃ X ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ d₁ d₂ : Fin 2 → ℝ,
        !![(0 : ℂ), 0; 0, 1] = U₁ * Matrix.diagonal (fun i => (d₁ i : ℂ)) * Xᴴ ∧
        !![(1 / 2 : ℂ), -1 / 2; -1 / 2, 1 / 2] =
          U₂ * Matrix.diagonal (fun i => (d₂ i : ℂ)) * Xᴴ := by
  rintro ⟨U₁, hU₁, U₂, hU₂, X, hX, d₁, d₂, h1, h2⟩
  set A₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 0, 1] with hA₁
  set A₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -1 / 2; -1 / 2, 1 / 2] with hA₂
  set D₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i => (d₁ i : ℂ)) with hD₁
  set D₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i => (d₂ i : ℂ)) with hD₂
  have hU₁' : U₁ᴴ * U₁ = 1 := (Matrix.mem_unitaryGroup_iff').mp hU₁
  have hU₂' : U₂ᴴ * U₂ = 1 := (Matrix.mem_unitaryGroup_iff').mp hU₂
  have hX' : Xᴴ * X = 1 := (Matrix.mem_unitaryGroup_iff').mp hX
  have hD₁h : D₁ᴴ = D₁ := by
    rw [hD₁, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
  have hD₂h : D₂ᴴ = D₂ := by
    rw [hD₂, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
  -- A^H A = A for these projections
  have hP₁ : A₁ᴴ * A₁ = A₁ := by
    rw [hA₁]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hP₂ : A₂ᴴ * A₂ = A₂ := by
    rw [hA₂]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> ring
  have e₁ : A₁ = X * (D₁ * D₁) * Xᴴ := by
    rw [← hP₁, h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD₁h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ᴴ U₁, hU₁', Matrix.one_mul]
  have e₂ : A₂ = X * (D₂ * D₂) * Xᴴ := by
    rw [← hP₂, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD₂h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₂ᴴ U₂, hU₂', Matrix.one_mul]
  have hcomm : (D₁ * D₁) * (D₂ * D₂) = (D₂ * D₂) * (D₁ * D₁) := by
    rw [hD₁, hD₂]; simp only [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  have hc : A₁ * A₂ = A₂ * A₁ := by
    rw [e₁, e₂]
    calc X * (D₁ * D₁) * Xᴴ * (X * (D₂ * D₂) * Xᴴ)
        = X * ((D₁ * D₁) * (Xᴴ * X) * (D₂ * D₂)) * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = X * ((D₂ * D₂) * (Xᴴ * X) * (D₁ * D₁)) * Xᴴ := by
          rw [hX', Matrix.mul_one, Matrix.mul_one, hcomm]
      _ = X * (D₂ * D₂) * Xᴴ * (X * (D₁ * D₁) * Xᴴ) := by simp only [Matrix.mul_assoc]
  have := congrFun (congrFun hc 0) 1
  rw [hA₁, hA₂] at this
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

end Sol423353

theorem OMA.solution : type_of% @OMA.S_mo_423353.main := Sol423353.X423353
