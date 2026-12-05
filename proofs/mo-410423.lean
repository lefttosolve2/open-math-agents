import OMAStatements.S_mo_410423

open OMA.S_mo_410423
open scoped ComplexStarModule Matrix.Norms.Frobenius

private def coordinates (n : ℕ) : Square n →ₗ[ℝ] Coordinates n where
  toFun X := WithLp.toLp 2 fun (b, i, j) => if b then (X i j).re else (X i j).im
  map_add' X Y := by
    ext ⟨b, i, j⟩
    cases b
    · exact Complex.add_im (X i j) (Y i j)
    · exact Complex.add_re (X i j) (Y i j)
  map_smul' r X := by
    ext ⟨b, i, j⟩
    cases b
    · exact Complex.smul_im r (X i j)
    · exact Complex.smul_re r (X i j)

private lemma coordinates_norm_sq {n : ℕ} (X : Square n) :
    ‖coordinates n X‖ ^ 2 = ‖X‖ ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ 2 := by positivity
  rw [PiLp.norm_sq_eq_of_L2, Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
  change (∑ k : Bool × (Fin n × Fin n),
    ‖if k.1 then (X k.2.1 k.2.2).re else (X k.2.1 k.2.2).im‖ ^ 2) = _
  simp [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
    Complex.normSq_apply, ← sq, Finset.sum_add_distrib]

private lemma hermitian_finrank (n : ℕ) :
    Module.finrank ℝ (HermitianSpace n) = n ^ 2 := by
  let e : Square n ≃ₗ[ℝ] HermitianSpace n × HermitianSpace n := by
    apply LinearEquiv.ofBijective (realPart.prod imaginaryPart)
    constructor
    · intro X Y h
      exact ComplexStarModule.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨X, Y⟩
      let x : selfAdjoint (Square n) := X
      let y : selfAdjoint (Square n) := Y
      refine ⟨(x : Square n) + Complex.I • (y : Square n), Prod.ext ?_ ?_⟩
      · change realPart ((x : Square n) + Complex.I • (y : Square n)) = x
        rw [map_add, realPart_I_smul, selfAdjoint.realPart_coe,
          selfAdjoint.imaginaryPart_coe, neg_zero, add_zero]
      · change imaginaryPart ((x : Square n) + Complex.I • (y : Square n)) = y
        rw [map_add, imaginaryPart_I_smul, selfAdjoint.imaginaryPart_coe,
          selfAdjoint.realPart_coe, zero_add]
  have h := e.finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ (Square n),
    Complex.finrank_real_complex, Module.finrank_matrix] at h
  simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h
  rw [pow_two]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B α β hα hβ
  let S := selfAdjoint.submodule ℝ (Square n)
  let comm : Square n →ₗ[ℝ] Square n :=
    LinearMap.mulRight ℝ (B : Square n) - LinearMap.mulLeft ℝ (B : Square n)
  let f := Real.sqrt α • (coordinates n).comp S.subtype
  let g := Real.sqrt β • (coordinates n).comp (comm.comp S.subtype)
  refine ⟨hermitian_finrank n, (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    (f.prod g), WithLp.toLp 2 (f A, 0), fun X => ?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖f X - f A‖ ^ 2 + ‖g X - 0‖ ^ 2 = _
  rw [← map_sub, sub_zero]
  simp only [f, g, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.coe_sub, comm, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    norm_smul_of_nonneg (Real.sqrt_nonneg α), norm_smul_of_nonneg (Real.sqrt_nonneg β), mul_pow,
    Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le, coordinates_norm_sq]
