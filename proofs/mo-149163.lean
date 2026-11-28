import OMAStatements.S_mo_149163

open scoped Matrix

private lemma charpoly_transpose_mul_eq {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (h : n ≤ T) :
    (Xᵀ * X).charpoly = Polynomial.X ^ (T - n) * (X * Xᵀ).charpoly := by
  let e : Fin n ⊕ Fin (T - n) ≃ Fin T :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  let M : Matrix (Fin n) (Fin n ⊕ Fin (T - n)) ℝ := X.submatrix id e
  have hre : Matrix.reindex e.symm e.symm (Xᵀ * X) = Mᵀ * M := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Equiv.symm_symm, M, id_eq]
  have hMM : M * Mᵀ = X * Xᵀ := by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    exact Equiv.sum_comp e (fun k => X i k * X j k)
  let A : Matrix (Fin n ⊕ Fin (T - n)) (Fin n ⊕ Fin (T - n)) ℝ :=
    fun i j => Sum.elim (fun i' => M i' j) (fun _ => 0) i
  let B : Matrix (Fin n ⊕ Fin (T - n)) (Fin n ⊕ Fin (T - n)) ℝ :=
    fun i j => Sum.elim (fun j' => Mᵀ i j') (fun _ => 0) j
  have hBA : B * A = Mᵀ * M := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [A, B, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
  have hAB : A * B = Matrix.fromBlocks (M * Mᵀ) 0 0 (0 : Matrix (Fin (T - n)) (Fin (T - n)) ℝ) := by
    ext i j
    rw [Matrix.mul_apply]
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, A, B, Sum.elim_inl]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, A, B, Sum.elim_inl, Sum.elim_inr,
        mul_zero, Finset.sum_const_zero]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, A, B, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, A, B, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero]
  have h0 : (0 : Matrix (Fin (T - n)) (Fin (T - n)) ℝ).charpoly = Polynomial.X ^ (T - n) := by
    rw [Matrix.charpoly_zero, Fintype.card_fin]
  calc
    (Xᵀ * X).charpoly = (Matrix.reindex e.symm e.symm (Xᵀ * X)).charpoly :=
      (Matrix.charpoly_reindex e.symm (Xᵀ * X)).symm
    _ = (Mᵀ * M).charpoly := by rw [hre]
    _ = (B * A).charpoly := by rw [hBA]
    _ = (A * B).charpoly := Matrix.charpoly_mul_comm B A
    _ = (Matrix.fromBlocks (M * Mᵀ) 0 0 (0 : Matrix (Fin (T - n)) (Fin (T - n)) ℝ)).charpoly := by
      rw [hAB]
    _ = (M * Mᵀ).charpoly * (0 : Matrix (Fin (T - n)) (Fin (T - n)) ℝ).charpoly :=
      Matrix.charpoly_fromBlocks_zero₁₂ _ _ _
    _ = (X * Xᵀ).charpoly * Polynomial.X ^ (T - n) := by rw [hMM, h0]
    _ = Polynomial.X ^ (T - n) * (X * Xᵀ).charpoly := mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_mo_149163.main := by
  intro n T X h
  refine ⟨charpoly_transpose_mul_eq X h, ?_⟩
  intro μ hμ
  have hs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hinv_mul : (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ * μ = 1 := by
    have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
    have hne : Real.sqrt μ ≠ 0 := hs_pos.ne'
    calc
      (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ * μ
          = (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ * (Real.sqrt μ * Real.sqrt μ) := by rw [hsq]
      _ = ((Real.sqrt μ)⁻¹ * Real.sqrt μ) * ((Real.sqrt μ)⁻¹ * Real.sqrt μ) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ hne]
      _ = 1 := one_mul 1
  let toFun : OMA.S_mo_149163.spatialModes X μ → OMA.S_mo_149163.temporalModes X μ := fun v =>
    ⟨(Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.val), by
      have hv : (X * Xᵀ) *ᵥ v.val = μ • v.val :=
        (Module.End.mem_eigenspace_iff).mp v.property
      rw [OMA.S_mo_149163.temporalModes, Module.End.mem_eigenspace_iff]
      change (Xᵀ * X) *ᵥ ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.val)) = μ • ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.val))
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        hv, Matrix.mulVec_smul, smul_comm]⟩
  let invFun : OMA.S_mo_149163.temporalModes X μ → OMA.S_mo_149163.spatialModes X μ := fun w =>
    ⟨(Real.sqrt μ)⁻¹ • (X *ᵥ w.val), by
      have hw : (Xᵀ * X) *ᵥ w.val = μ • w.val :=
        (Module.End.mem_eigenspace_iff).mp w.property
      rw [OMA.S_mo_149163.spatialModes, Module.End.mem_eigenspace_iff]
      change (X * Xᵀ) *ᵥ ((Real.sqrt μ)⁻¹ • (X *ᵥ w.val)) = μ • ((Real.sqrt μ)⁻¹ • (X *ᵥ w.val))
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        hw, Matrix.mulVec_smul, smul_comm]⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    map_add' := fun v₁ v₂ => by
      apply Subtype.ext
      change (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ (v₁.val + v₂.val)) =
        (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v₁.val) + (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v₂.val)
      rw [Matrix.mulVec_add, smul_add]
    map_smul' := fun r v => by
      apply Subtype.ext
      change (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ (r • v.val)) = r • ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.val))
      rw [Matrix.mulVec_smul, smul_comm]
    left_inv := fun v => by
      apply Subtype.ext
      have hv : (X * Xᵀ) *ᵥ v.val = μ • v.val :=
        (Module.End.mem_eigenspace_iff).mp v.property
      change (Real.sqrt μ)⁻¹ • (X *ᵥ ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.val))) = v.val
      rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, hv, smul_smul, hinv_mul, one_smul]
    right_inv := fun w => by
      apply Subtype.ext
      have hw : (Xᵀ * X) *ᵥ w.val = μ • w.val :=
        (Module.End.mem_eigenspace_iff).mp w.property
      change (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ ((Real.sqrt μ)⁻¹ • (X *ᵥ w.val))) = w.val
      rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, hw, smul_smul, hinv_mul, one_smul]
  }, ?_, ?_, ?_⟩
  · intro v
    rfl
  · intro w
    rfl
  · intro v w
    have hw : (X * Xᵀ) *ᵥ w.val = μ • w.val :=
      (Module.End.mem_eigenspace_iff).mp w.property
    change dotProduct ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.val)) ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ w.val)) =
      dotProduct v.val w.val
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hdot : dotProduct (Xᵀ *ᵥ v.val) (Xᵀ *ᵥ w.val) = μ * dotProduct v.val w.val := by
      calc
        dotProduct (Xᵀ *ᵥ v.val) (Xᵀ *ᵥ w.val)
            = dotProduct (v.val ᵥ* X) (Xᵀ *ᵥ w.val) := by rw [Matrix.mulVec_transpose]
        _ = dotProduct v.val (X *ᵥ (Xᵀ *ᵥ w.val)) :=
            (Matrix.dotProduct_mulVec v.val X (Xᵀ *ᵥ w.val)).symm
        _ = dotProduct v.val ((X * Xᵀ) *ᵥ w.val) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct v.val (μ • w.val) := by rw [hw]
        _ = μ * dotProduct v.val w.val := by rw [dotProduct_smul, smul_eq_mul]
    rw [hdot]
    calc
      (Real.sqrt μ)⁻¹ * ((Real.sqrt μ)⁻¹ * (μ * dotProduct v.val w.val))
          = ((Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ * μ) * dotProduct v.val w.val := by ring
      _ = 1 * dotProduct v.val w.val := by rw [hinv_mul]
      _ = dotProduct v.val w.val := one_mul _
