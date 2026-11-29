import OMAStatements.S_mo_72143

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72143.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 2
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let A₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 3; 1, 0]
  let v : Fin 2 → ℂ := ![0, 1]
  have inv_eq : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ),
      IsUnit M.det → M.mulVec w = v → M⁻¹.mulVec v = w := by
    intro M w hM hMw
    rw [← hMw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
  have hA₁ : IsUnit A₁.det := isUnit_iff_ne_zero.mpr (by norm_num [A₁, Matrix.det_fin_two])
  have hA₂ : IsUnit A₂.det := isUnit_iff_ne_zero.mpr (by norm_num [A₂, Matrix.det_fin_two])
  have hS₁ : IsUnit (A₁ + (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det :=
    isUnit_iff_ne_zero.mpr (by norm_num [A₁, Matrix.det_fin_two])
  have hS₂ : IsUnit (A₂ + (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det :=
    isUnit_iff_ne_zero.mpr (by norm_num [A₂, Matrix.det_fin_two])
  have hinv₁ : A₁⁻¹.mulVec v = ![1, 0] :=
    inv_eq A₁ ![1, 0] hA₁ (by ext i; fin_cases i <;> norm_num [A₁, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hinv₂ : A₂⁻¹.mulVec v = ![1, 0] :=
    inv_eq A₂ ![1, 0] hA₂ (by ext i; fin_cases i <;> norm_num [A₂, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hSinv₁ : (A₁ + (2 : ℂ) • 1)⁻¹.mulVec v = ![-1 / 3, 2 / 3] :=
    inv_eq _ ![-1 / 3, 2 / 3] hS₁ (by
      ext i; fin_cases i <;> norm_num [A₁, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hSinv₂ : (A₂ + (2 : ℂ) • 1)⁻¹.mulVec v = ![-3, 2] :=
    inv_eq _ ![-3, 2] hS₂ (by
      ext i; fin_cases i <;> norm_num [A₂, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have heq : ![-1 / 3, (2 / 3 : ℂ)] = ![-3, 2] := by
    rw [← hSinv₁, hF A₁ 2 v hA₁ hS₁, hinv₁, ← hinv₂, ← hF A₂ 2 v hA₂ hS₂, hSinv₂]
  have h0 : (-1 / 3 : ℂ) = -3 := by simpa using congr_fun heq 0
  norm_num at h0
