import OMAStatements.S_mo_194176

open OMA.S_mo_194176
open Matrix ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_194176.main := by
  intro n g
  classical
  set G : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ) with hG
  have h1 : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * G = 1 := by
    rw [hG, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinj : Function.Injective G.mulVec := by
    intro x y hxy
    have h2 := congrArg
      (fun z => ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) hxy
    simpa only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] using h2
  have hA : (Gᴴ * G).PosDef := Matrix.PosDef.conjTranspose_mul_self G hinj
  set W := hA.1.eigenvectorUnitary with hW
  have hD : (W : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Gᴴ * G) * (W : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    have h3 := hA.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h3
    rw [← Matrix.star_eq_conjTranspose]
    exact h3
  set s : Fin n → ℝ := fun i => Real.sqrt (hA.1.eigenvalues i) with hsdef
  have hs : ∀ i, s i ≠ 0 := fun i => (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
  have hss : ∀ i, s i * s i = hA.1.eigenvalues i :=
    fun i => Real.mul_self_sqrt (hA.eigenvalues_pos i).le
  set c : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => ((s i : ℂ))⁻¹) with hcdef
  have hc : cᴴ = c := by
    rw [hcdef, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  refine ⟨c * (W : Matrix (Fin n) (Fin n) ℂ)ᴴ * Gᴴ, ?_, W, W.2,
    fun i => (hA.1.eigenvalues i : ℂ) / (s i : ℂ), ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have h4 : c * (W : Matrix (Fin n) (Fin n) ℂ)ᴴ * Gᴴ * (c * (W : Matrix (Fin n) (Fin n) ℂ)ᴴ * Gᴴ)ᴴ
        = c * ((W : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Gᴴ * G) * (W : Matrix (Fin n) (Fin n) ℂ)) * c := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hc, Matrix.mul_assoc]
    rw [h4, hD, hcdef, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [← hss i]
    have := hs i
    push_cast
    field_simp
    rfl
  · have h5 : c * (W : Matrix (Fin n) (Fin n) ℂ)ᴴ * Gᴴ * G * (W : Matrix (Fin n) (Fin n) ℂ)
        = c * ((W : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Gᴴ * G) * (W : Matrix (Fin n) (Fin n) ℂ)) := by
      simp only [Matrix.mul_assoc]
    rw [h5, hD, hcdef, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [inv_mul_eq_div]
    rfl
