import OMAStatements.S_mo_283320

open Polynomial

private lemma irred_X_sq_sub_two : Irreducible (X ^ 2 - C (2 : ℚ)) := by
  have hdeg : (X ^ 2 - C (2 : ℚ)).natDegree = 2 := by compute_degree!
  have hne0 : (X ^ 2 - C (2 : ℚ)) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hne0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => hne0 (by simp [hab, h])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      exact isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq ha0).mpr ha)
    · by_cases hb : b.natDegree = 0
      · right
        exact isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq hb0).mpr hb)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        let c1 := a.coeff 1
        let c0 := a.coeff 0
        have hc1 : c1 ≠ 0 := by
          change a.coeff 1 ≠ 0
          rw [← ha1]
          exact leadingCoeff_ne_zero.mpr ha0
        have ha_eq : a = C c1 * X + C c0 :=
          eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le ha1.le)
        let r : ℚ := -c0 / c1
        have hroot_a : a.eval r = 0 := by
          rw [ha_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp [hc1]
          ring
        have hroot : (X ^ 2 - C (2 : ℚ)).eval r = 0 := by
          rw [hab, eval_mul, hroot_a, zero_mul]
        simp only [eval_sub, eval_pow, eval_X, eval_C] at hroot
        have hr2 : (r : ℝ) ^ 2 = 2 := by exact_mod_cast sub_eq_zero.mp hroot
        have habs : |(r : ℝ)| = Real.sqrt 2 := by
          rw [← Real.sqrt_sq_eq_abs, hr2]
        have hrat : Real.sqrt 2 = ((|r| : ℚ) : ℝ) := by
          rw [Rat.cast_abs, habs]
        exact irrational_sqrt_two ⟨|r|, hrat.symm⟩

private lemma exists_complex_ringEquiv_sqrt_two :
    ∃ σ : ℂ ≃+* ℂ, σ (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ) := by
  let s : ℂ := (Real.sqrt 2 : ℂ)
  have hs_sq : s ^ 2 = 2 := by
    dsimp only [s]
    exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs_int : IsIntegral ℚ s := by
    refine ⟨X ^ 2 - C (2 : ℚ), monic_X_pow_sub_C 2 (by norm_num), ?_⟩
    simp [hs_sq]
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {s}
  let pb := IntermediateField.adjoin.powerBasis hs_int
  have hgen : (pb.gen : ℂ) = s := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  have hmin : minpoly ℚ pb.gen = X ^ 2 - C (2 : ℚ) := by
    symm
    refine minpoly.eq_of_irreducible_of_monic irred_X_sq_sub_two ?_
      (monic_X_pow_sub_C 2 (by norm_num))
    apply Subtype.ext
    change (E.val (aeval pb.gen (X ^ 2 - C (2 : ℚ))) : ℂ) = 0
    rw [← aeval_algHom_apply]
    simp [hgen, hs_sq]
  let negGen : E := -pb.gen
  have hnegGen_aeval : aeval negGen (minpoly ℚ pb.gen) = 0 := by
    rw [hmin]
    apply Subtype.ext
    change (E.val (aeval negGen (X ^ 2 - C (2 : ℚ))) : ℂ) = 0
    rw [← aeval_algHom_apply]
    have hneg_coe : (E.val negGen : ℂ) = -s := by simp [negGen, hgen]
    simp [hneg_coe, hs_sq]
  let f : E →ₐ[ℚ] E := pb.lift negGen hnegGen_aeval
  have hf_gen : f pb.gen = -pb.gen := pb.lift_gen negGen hnegGen_aeval
  have hff : f.comp f = AlgHom.id ℚ E := by
    apply pb.algHom_ext
    change f (f pb.gen) = pb.gen
    rw [hf_gen, map_neg, hf_gen, neg_neg]
  let e₀ : E ≃+* E := (AlgEquiv.ofAlgHom f f hff hff).toRingEquiv
  have he₀_gen : e₀ pb.gen = -pb.gen := hf_gen
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' E ℂ
  have hAlgCl : IsAlgClosure (Algebra.adjoin E (Set.range v)) ℂ :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let mpEquiv : MvPolynomial ι E ≃+* MvPolynomial ι E :=
    { toFun := MvPolynomial.map e₀.toRingHom
      invFun := MvPolynomial.map e₀.symm.toRingHom
      left_inv := fun p => by
        rw [MvPolynomial.map_map]
        have : e₀.symm.toRingHom.comp e₀.toRingHom = RingHom.id E := by
          ext a; simp
        rw [this, MvPolynomial.map_id]
      right_inv := fun p => by
        rw [MvPolynomial.map_map]
        have : e₀.toRingHom.comp e₀.symm.toRingHom = RingHom.id E := by
          ext a; simp
        rw [this, MvPolynomial.map_id]
      map_mul' := map_mul (MvPolynomial.map e₀.toRingHom)
      map_add' := map_add (MvPolynomial.map e₀.toRingHom) }
  let φ : Algebra.adjoin E (Set.range v) ≃+* Algebra.adjoin E (Set.range v) :=
    hv.1.aevalEquiv.symm.toRingEquiv.trans (mpEquiv.trans hv.1.aevalEquiv.toRingEquiv)
  let σAux := IsAlgClosure.equivOfEquivAux ℂ ℂ φ
  refine ⟨σAux.1, ?_⟩
  let x : Algebra.adjoin E (Set.range v) := algebraMap E (Algebra.adjoin E (Set.range v)) pb.gen
  have hx_coe : algebraMap (Algebra.adjoin E (Set.range v)) ℂ x = s := by
    change (pb.gen : ℂ) = s
    exact hgen
  have hφx : φ x = algebraMap E (Algebra.adjoin E (Set.range v)) (-pb.gen) := by
    have hC : ∀ a : E, hv.1.aevalEquiv (MvPolynomial.C a) =
        algebraMap E (Algebra.adjoin E (Set.range v)) a := fun a => by
      change hv.1.aevalEquiv (algebraMap E (MvPolynomial ι E) a) = _
      exact AlgEquiv.commutes hv.1.aevalEquiv a
    have hsymm : hv.1.aevalEquiv.symm x = MvPolynomial.C pb.gen := by
      apply hv.1.aevalEquiv.injective
      rw [AlgEquiv.apply_symm_apply, hC]
    change hv.1.aevalEquiv (mpEquiv (hv.1.aevalEquiv.symm x)) = _
    rw [hsymm]
    change hv.1.aevalEquiv (MvPolynomial.map e₀.toRingHom (MvPolynomial.C pb.gen)) = _
    rw [MvPolynomial.map_C]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he₀_gen]
    exact hC (-pb.gen)
  have hcomm := congrArg (fun g => g x) σAux.2
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe] at hcomm
  rw [hx_coe, hφx] at hcomm
  rw [hcomm]
  change ((-pb.gen : E) : ℂ) = -s
  simp [hgen]

theorem OMA.solution : type_of% @OMA.S_mo_283320.main := by
  obtain ⟨σ, hσ⟩ := exists_complex_ringEquiv_sqrt_two
  let inc : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    { toFun := fun g => ⟨g.1, g.2.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ρ : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    (Matrix.SpecialLinearGroup.map σ.toRingHom).comp inc
  refine ⟨ρ, ?_, ?_⟩
  · intro g₁ g₂ h
    apply Subtype.ext
    ext i j
    apply σ.injective
    have hij := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ => M.1 i j) h
    exact hij
  · rintro ⟨P, hP⟩
    let r : ℝ := Real.sqrt 2 / 2
    let ω : ℂ := (r : ℂ) + (r : ℂ) * Complex.I
    have hstar : star ω = (r : ℂ) - (r : ℂ) * Complex.I := by
      simp only [ω, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hω_mul : ω * star ω = 1 := by
      have hr2 : r ^ 2 = 1 / 2 := by
        dsimp only [r]
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hstar]
      calc ω * ((r : ℂ) - (r : ℂ) * Complex.I)
          = ((r : ℂ) ^ 2 + (r : ℂ) ^ 2) := by
              dsimp only [ω]
              ring_nf
              rw [Complex.I_sq]
              ring
        _ = (((r ^ 2 + r ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
        _ = 1 := by rw [hr2]; norm_num
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![ω, star ω]
    have hM_mem : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      refine ⟨?_, ?_⟩
      · change M ∈ Matrix.unitaryGroup (Fin 2) ℂ
        rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] <;>
          exact hω_mul
      · change M.det = 1
        simp only [M, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        exact hω_mul
    let g : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨M, hM_mem⟩
    have hPg := hP g
    have htr : Matrix.trace ((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hPg]
      calc Matrix.trace ((P : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) *
            ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
          = Matrix.trace (((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
              (P : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
              rw [Matrix.trace_mul_cycle]
        _ = Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) := by
              have hinv : ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
                  (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
                exact_mod_cast P.inv_mul
              rw [hinv, one_mul]
    have htr_g : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) = (Real.sqrt 2 : ℂ) := by
      simp only [g, M, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hstar, ω]
      have h2r : (r : ℂ) + (r : ℂ) = (Real.sqrt 2 : ℂ) := by
        dsimp only [r]
        push_cast
        ring
      linear_combination h2r
    have htr_ρg : Matrix.trace ((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        σ (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      exact (map_add σ (g.1 0 0) (g.1 1 1)).symm
    rw [htr_ρg, htr_g, hσ] at htr
    have hsq0 : (Real.sqrt 2 : ℂ) = 0 := by
      have h2 : (2 : ℂ) * (Real.sqrt 2 : ℂ) = 0 := by linear_combination -htr
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hsq0)
