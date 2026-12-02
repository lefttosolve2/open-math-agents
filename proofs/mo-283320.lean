import OMAStatements.S_mo_283320

/-!
We construct an injective group homomorphism `SU(2) →* SL₂(ℂ)` by applying entrywise a field
endomorphism of `ℂ` mapping `√2` to `-√2`, and show it is not conjugate to the inclusion by
comparing traces on `diag((1 + i)/√2, (1 - i)/√2)`.
-/

open scoped MatrixGroups

private structure TwistedC where
  val : ℂ

private def twistedCEquivFun : TwistedC ≃ ℂ where
  toFun := TwistedC.val
  invFun := TwistedC.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance : Field TwistedC := twistedCEquivFun.field

private noncomputable def twistedCEquiv : TwistedC ≃+* ℂ where
  toFun := TwistedC.val
  invFun := TwistedC.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private instance : IsAlgClosed TwistedC :=
  IsAlgClosed.of_ringEquiv ℂ TwistedC twistedCEquiv.symm

private theorem exists_ringHom_sqrt_two :
    ∃ σ : ℂ →+* ℂ, σ (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ) := by
  let s : ℂ := (Real.sqrt 2 : ℂ)
  have hs2 : s ^ 2 = 2 := by
    dsimp [s]
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  let p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hp_deg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hp_irred : Irreducible p := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hp_deg]) fun x hx => ?_
    have hx2 : x ^ 2 = 2 := by
      simpa [p, Polynomial.IsRoot, sub_eq_zero] using hx
    have hreal : (x : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      exact_mod_cast hx2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hreal with h | h
    · exact irrational_sqrt_two.ne_rat x h.symm
    · exact irrational_sqrt_two.ne_rat (-x) (by push_cast; linarith)
  have : Fact (Irreducible p) := ⟨hp_irred⟩
  let F := AdjoinRoot p
  have hroot_sq : (AdjoinRoot.root p) ^ 2 = 2 := by
    have h := AdjoinRoot.eval₂_root p
    simpa [p, sub_eq_zero] using h
  have hroot_neg : Polynomial.aeval (-AdjoinRoot.root p) p = 0 := by
    simp [p, hroot_sq]
  let τF : F →ₐ[ℚ] F :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ F) (-AdjoinRoot.root p)
      (by simpa [Polynomial.aeval_def] using hroot_neg)
  have hτF_root : τF (AdjoinRoot.root p) = -AdjoinRoot.root p :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hτF_id : τF.comp τF = AlgHom.id ℚ F := by
    apply AdjoinRoot.algHom_ext
    change τF (τF (AdjoinRoot.root p)) = AdjoinRoot.root p
    rw [hτF_root, map_neg, hτF_root, neg_neg]
  let σF : F ≃+* F := (AlgEquiv.ofAlgHom τF τF hτF_id hτF_id).toRingEquiv
  have hσF_root : σF (AdjoinRoot.root p) = -AdjoinRoot.root p := hτF_root
  let ιF : F →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) s (by simp [p, hs2])
  have hιF_root : ιF (AdjoinRoot.root p) = s := AdjoinRoot.lift_root _
  let : Algebra F ℂ := ιF.toAlgebra
  have : FaithfulSMul F ℂ :=
    (faithfulSMul_iff_algebraMap_injective F ℂ).mpr ιF.injective
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' F ℂ
  let S := Algebra.adjoin F (Set.range v)
  have hS_alg : Algebra.IsAlgebraic S ℂ := hv.isAlgebraic
  let τ : F →+* ℂ := ιF.comp σF.toRingHom
  let φ0 : MvPolynomial ι F →+* ℂ := MvPolynomial.eval₂Hom τ v
  let φ : S →+* ℂ := φ0.comp hv.1.aevalEquiv.symm.toRingHom
  have hφ0_eq :
      φ0 = (MvPolynomial.aeval v).toRingHom.comp
        (MvPolynomial.mapEquiv ι σF).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ0, τ, MvPolynomial.eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
        RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.aeval_C]
      rfl
    · intro i
      simp [φ0]
  have h_aeval_inj : Function.Injective (MvPolynomial.aeval v : MvPolynomial ι F →ₐ[F] ℂ) := by
    have : (MvPolynomial.aeval v : MvPolynomial ι F →ₐ[F] ℂ) =
        (IsScalarTower.toAlgHom F S ℂ).comp hv.1.aevalEquiv.toAlgHom := by
      ext x
      simp
    rw [this]
    exact Subtype.val_injective.comp hv.1.aevalEquiv.injective
  have hφ0_inj : Function.Injective φ0 := by
    rw [hφ0_eq]
    exact h_aeval_inj.comp (MvPolynomial.mapEquiv ι σF).injective
  have hφ_inj : Function.Injective φ := hφ0_inj.comp hv.1.aevalEquiv.symm.injective
  let φT : S →+* TwistedC := twistedCEquiv.symm.toRingHom.comp φ
  have hφT_inj : Function.Injective φT := twistedCEquiv.symm.injective.comp hφ_inj
  let : Algebra S TwistedC := φT.toAlgebra
  have : Module.IsTorsionFree S TwistedC :=
    Module.IsTorsionFree.of_smul_eq_zero fun r m hrm => by
      change φT r * m = 0 at hrm
      rcases mul_eq_zero.mp hrm with hr | hm
      · left; exact hφT_inj (hr.trans (map_zero φT).symm)
      · right; exact hm
  let f : ℂ →ₐ[S] TwistedC := IsAlgClosed.lift
  refine ⟨twistedCEquiv.toRingHom.comp f.toRingHom, ?_⟩
  let r0 : F := AdjoinRoot.root p
  have hr0_mem : algebraMap S ℂ (algebraMap F S r0) = s := by
    rw [← IsScalarTower.algebraMap_apply F S ℂ]
    exact hιF_root
  have h_aeval_C : hv.1.aevalEquiv.symm (algebraMap F S r0) = MvPolynomial.C r0 := by
    rw [AlgEquiv.symm_apply_eq]
    exact (AlgEquiv.commutes hv.1.aevalEquiv r0).symm
  calc (twistedCEquiv.toRingHom.comp f.toRingHom) s
      = twistedCEquiv (f (algebraMap S ℂ (algebraMap F S r0))) := by
        rw [← hr0_mem]; rfl
    _ = twistedCEquiv (algebraMap S TwistedC (algebraMap F S r0)) := by
        rw [f.commutes]
    _ = twistedCEquiv (twistedCEquiv.symm (φ (algebraMap F S r0))) := rfl
    _ = φ (algebraMap F S r0) := twistedCEquiv.apply_symm_apply _
    _ = φ0 (hv.1.aevalEquiv.symm (algebraMap F S r0)) := rfl
    _ = φ0 (MvPolynomial.C r0) := by rw [h_aeval_C]
    _ = τ r0 := by simp [φ0]
    _ = ιF (σF r0) := rfl
    _ = ιF (-r0) := by rw [hσF_root]
    _ = -ιF r0 := map_neg ιF r0
    _ = -s := by rw [hιF_root]

theorem OMA.solution : type_of% @OMA.S_mo_283320.main := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_sqrt_two
  let toSL : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    { toFun := fun g => ⟨g.1, g.2.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ρ : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    (Matrix.SpecialLinearGroup.map σ).comp toSL
  refine ⟨ρ, ?_, ?_⟩
  · intro a b hab
    ext i j
    have hmat := congr_arg (fun X : Matrix.SpecialLinearGroup (Fin 2) ℂ => X i j) hab
    simp only [ρ, toSL, MonoidHom.comp_apply, MonoidHom.coe_mk,
      Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply] at hmat
    exact σ.injective hmat
  · rintro ⟨P, hP⟩
    let s : ℂ := (Real.sqrt 2 : ℂ)
    have hs_ne : s ≠ 0 := by
      dsimp [s]
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hs2 : s * s = 2 := by
      dsimp [s]
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    let u : ℂ := (1 + Complex.I) / s
    have hstar_s : starRingEnd ℂ s = s := Complex.conj_ofReal _
    have hstar_u : star u = (1 - Complex.I) / s := by
      change starRingEnd ℂ ((1 + Complex.I) / s) = (1 - Complex.I) / s
      rw [map_div₀, hstar_s, map_add, map_one, Complex.conj_I, ← sub_eq_add_neg]
    have hu_mul : u * star u = 1 := by
      rw [hstar_u, div_mul_div_comm, hs2]
      have hI : (1 + Complex.I) * (1 - Complex.I) = 2 := by
        ring_nf
        norm_num [Complex.I_sq]
      rw [hI]
      norm_num
    have hstar_u_mul : star u * u = 1 := by
      rw [mul_comm, hu_mul]
    have hu_conj : u * starRingEnd ℂ u = 1 := hu_mul
    have hconj_u : starRingEnd ℂ u * u = 1 := hstar_u_mul
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![u, 0; 0, star u]
    have hM_unitary : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, hu_conj, hconj_u]
    have hM_det : M.det = 1 := by
      simp [M, Matrix.det_fin_two, hu_conj]
    let g : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨M, hM_unitary, hM_det⟩
    have hM_tr : M.trace = s := by
      have hu_add : u + star u = s := by
        rw [hstar_u]
        dsimp [u]
        field_simp [hs_ne]
        calc 1 + Complex.I + (1 - Complex.I) = 2 := by ring
          _ = s * s := hs2.symm
          _ = s ^ 2 := by ring
      simpa [M, Matrix.trace, Fin.sum_univ_two] using hu_add
    have hg_eq := hP g
    have htr_eq := congr_arg Matrix.trace hg_eq
    have htr_lhs :
        Matrix.trace ((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          -s := by
      have hcoe :
          ((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
            σ.mapMatrix M := rfl
      have htr_map : (σ.mapMatrix M).trace = σ M.trace := by
        simp [Matrix.trace, Fin.sum_univ_two, map_add]
      rw [hcoe, htr_map, hM_tr]
      exact hσ
    have htr_rhs :
        Matrix.trace
          ((P : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) *
            ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) = s := by
      rw [Matrix.trace_mul_cycle, show ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 from P.inv_mul, one_mul]
      exact hM_tr
    rw [htr_lhs, htr_rhs] at htr_eq
    have h2s : (2 : ℂ) * s = 0 := by
      calc (2 : ℂ) * s = s - (-s) := by ring
        _ = s - s := by rw [htr_eq]
        _ = 0 := sub_self s
    rcases mul_eq_zero.mp h2s with h2 | hs0
    · norm_num at h2
    · exact hs_ne hs0
