import OMAStatements.S_mo_463165

open Matrix TensorProduct

namespace Mo463165

/-! ## The commutator subgroup of `GL_2(ℝ)` -/

theorem ker_det_le : (Matrix.GeneralLinearGroup.det : GL (Fin 2) ℝ →* ℝˣ).ker ≤
    commutator (GL (Fin 2) ℝ) := by
  intro g hg
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    have h1 := congrArg Units.val (MonoidHom.mem_ker.mp hg)
    rw [Matrix.GeneralLinearGroup.val_det_apply] at h1
    simpa using h1
  let s : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨(g : Matrix (Fin 2) (Fin 2) ℝ), hdet⟩
  have hs : Matrix.SpecialLinearGroup.toGL s = g := Units.ext rfl
  have htop : commutator (Matrix.SpecialLinearGroup (Fin 2) ℝ) = ⊤ :=
    Matrix.SL2.commutator_eq_top (a := (2 : ℝ)) two_ne_zero (by norm_num)
  have hsmem : s ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) ℝ) := by
    rw [htop]
    exact Subgroup.mem_top s
  have hmap := Subgroup.mem_map_of_mem Matrix.SpecialLinearGroup.toGL hsmem
  rw [map_commutator_eq, hs] at hmap
  rw [_root_.commutator_def]
  exact Subgroup.commutator_mono le_top le_top hmap

theorem commutator_eq : commutator (GL (Fin 2) ℝ) =
    (Matrix.GeneralLinearGroup.det : GL (Fin 2) ℝ →* ℝˣ).ker :=
  le_antisymm (Abelianization.commutator_subset_ker _) ker_det_le

/-! ## `ℝˣ ⊗ ℝ ≅ ℝ ⊗ ℝ` -/

noncomputable def logHom : Additive ℝˣ →+ ℝ where
  toFun u := Real.log |((Additive.toMul u : ℝˣ) : ℝ)|
  map_zero' := by simp
  map_add' u v := by
    simp only [toMul_add, Units.val_mul, abs_mul]
    exact Real.log_mul (abs_ne_zero.mpr (Additive.toMul u).ne_zero)
      (abs_ne_zero.mpr (Additive.toMul v).ne_zero)

noncomputable def expHom : ℝ →+ Additive ℝˣ where
  toFun x := Additive.ofMul (Units.mk0 (Real.exp x) (Real.exp_pos x).ne')
  map_zero' := by
    rw [← ofMul_one]
    congr 1
    ext
    simp
  map_add' x y := by
    rw [← ofMul_mul]
    congr 1
    ext
    simp [Real.exp_add]

theorem logHom_apply (u : Additive ℝˣ) :
    logHom u = Real.log |((Additive.toMul u : ℝˣ) : ℝ)| := rfl

theorem toMul_expHom (x : ℝ) :
    Additive.toMul (expHom x) = Units.mk0 (Real.exp x) (Real.exp_pos x).ne' := rfl

theorem logHom_expHom (x : ℝ) : logHom (expHom x) = x := by
  rw [logHom_apply, toMul_expHom, Units.val_mk0, abs_of_pos (Real.exp_pos x), Real.log_exp]

noncomputable def logLin : Additive ℝˣ →ₗ[ℤ] ℝ where
  toFun := logHom
  map_add' := logHom.map_add
  map_smul' n u := map_zsmul logHom n u

noncomputable def expLin : ℝ →ₗ[ℤ] Additive ℝˣ where
  toFun := expHom
  map_add' := expHom.map_add
  map_smul' n x := map_zsmul expHom n x

theorem negOne_tmul (y : ℝ) : (Additive.ofMul (-1 : ℝˣ)) ⊗ₜ[ℤ] y = 0 := by
  have hy : y = (2 : ℤ) • (y / 2) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have hsq : ((-1 : ℝˣ) ^ (2 : ℤ)) = 1 := by
    ext
    simp
  rw [hy, ← TensorProduct.smul_tmul, ← ofMul_zpow, hsq, ofMul_one, TensorProduct.zero_tmul]

theorem expHom_logHom_tmul (u : Additive ℝˣ) (y : ℝ) :
    (expHom (logHom u)) ⊗ₜ[ℤ] y = u ⊗ₜ[ℤ] y := by
  have hv : ((Additive.toMul u : ℝˣ) : ℝ) ≠ 0 := (Additive.toMul u).ne_zero
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have he : expHom (logHom u) = Additive.ofMul (-1 : ℝˣ) + u := by
      apply Additive.toMul.injective
      rw [toMul_add, toMul_ofMul, toMul_expHom]
      ext
      rw [Units.val_mk0, logHom_apply, Real.exp_log (abs_pos.mpr hv), abs_of_neg hneg]
      simp
    rw [he, TensorProduct.add_tmul, negOne_tmul, zero_add]
  · have he : expHom (logHom u) = u := by
      apply Additive.toMul.injective
      rw [toMul_expHom]
      ext
      rw [Units.val_mk0, logHom_apply, Real.exp_log (abs_pos.mpr hv), abs_of_pos hpos]
    rw [he]

noncomputable def unitsTensor : (Additive ℝˣ ⊗[ℤ] ℝ) ≃+ (ℝ ⊗[ℤ] ℝ) where
  toFun t := TensorProduct.map logLin LinearMap.id t
  invFun t := TensorProduct.map expLin LinearMap.id t
  left_inv t := by
    dsimp only
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u y =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
      exact expHom_logHom_tmul u y
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv t := by
    dsimp only
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
      change logHom (expHom x) ⊗ₜ[ℤ] y = x ⊗ₜ[ℤ] y
      rw [logHom_expHom]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  map_add' a b := map_add _ a b

/-! ## The abelianization and `H_1` -/

noncomputable def abEquiv : Abelianization (GL (Fin 2) ℝ) ≃* ℝˣ :=
  (QuotientGroup.quotientMulEquivOfEq commutator_eq).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ Matrix.GeneralLinearGroup.det_surjective)

end Mo463165

theorem OMA.solution : type_of% @OMA.S_mo_463165.main := by
  refine ⟨Mo463165.commutator_eq, ?_⟩
  let e1 := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℝ (GL (Fin 2) ℝ) ℝ)
  let e2 : (Additive (Abelianization (GL (Fin 2) ℝ)) ⊗[ℤ] ℝ) ≃ₗ[ℤ] (Additive ℝˣ ⊗[ℤ] ℝ) :=
    TensorProduct.congr (MulEquiv.toAdditive Mo463165.abEquiv).toIntLinearEquiv
      (LinearEquiv.refl ℤ ℝ)
  exact ⟨e1.trans (e2.toAddEquiv.trans Mo463165.unitsTensor)⟩
