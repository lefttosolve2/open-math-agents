import OMAStatements.S_mo_501946

open Module MeasureTheory OMA.S_mo_501946

private theorem det_factorization {E : Type*} [AddCommGroup E] [Module ℝ E] {m n : ℕ}
    (A : (Fin m → ℝ) →ₗ[ℝ] E) (B : E →ₗ[ℝ] (Fin m → ℝ))
    (A' : (Fin n → ℝ) →ₗ[ℝ] E) (B' : E →ₗ[ℝ] (Fin n → ℝ))
    (h : A.comp B = A'.comp B') :
    LinearMap.det (1 + B.comp A) = LinearMap.det (1 + B'.comp A') := by
  classical
  let W := LinearMap.range A ⊔ LinearMap.range A'
  let AW := A.codRestrict W fun x => (show LinearMap.range A ≤ W from le_sup_left) (LinearMap.mem_range_self A x)
  let AW' := A'.codRestrict W fun x => (show LinearMap.range A' ≤ W from le_sup_right) (LinearMap.mem_range_self A' x)
  let BW := B.comp W.subtype
  let BW' := B'.comp W.subtype
  have hW : AW.comp BW = AW'.comp BW' := by
    ext x
    exact LinearMap.congr_fun h x
  let e := Module.finBasis ℝ W
  have compare {l : ℕ} (a : (Fin l → ℝ) →ₗ[ℝ] W) (b : W →ₗ[ℝ] (Fin l → ℝ)) :
      LinearMap.det (1 + b.comp a) = LinearMap.det (1 + a.comp b) := by
    let p := Pi.basisFun ℝ (Fin l)
    rw [← LinearMap.det_toMatrix p, ← LinearMap.det_toMatrix e, map_add, map_add,
      LinearMap.toMatrix_one, LinearMap.toMatrix_one,
      LinearMap.toMatrix_comp p e p, LinearMap.toMatrix_comp e p e]
    exact Matrix.det_one_add_mul_comm _ _
  change LinearMap.det (1 + BW.comp AW) = LinearMap.det (1 + BW'.comp AW')
  rw [compare AW BW, compare AW' BW', hW]

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem integrable_product (f g : C(X, ℝ)) :
    Integrable (fun x => f x * g x) μ :=
  (f.continuous.mul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def combine {m : ℕ} (u : Fin m → C(X, ℝ)) :
    (Fin m → ℝ) →ₗ[ℝ] C(X, ℝ) :=
  (Pi.basisFun ℝ (Fin m)).constr ℝ u

private noncomputable def integrate {m : ℕ} (v : Fin m → C(X, ℝ)) :
    C(X, ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun f i := ∫ x, v i x * f x ∂μ
  map_add' f g := by
    ext i
    change (∫ x, v i x * (f x + g x) ∂μ) = _
    simp only [mul_add]
    exact integral_add (integrable_product μ (v i) f) (integrable_product μ (v i) g)
  map_smul' c f := by
    ext i
    change (∫ x, v i x * (c * f x) ∂μ) = c * _
    simp_rw [mul_left_comm (v i _) c, integral_const_mul]

private theorem det_eq {m : ℕ} (u v : Fin m → C(X, ℝ)) :
    kernelDet μ u v = LinearMap.det (1 + (integrate μ v).comp (combine u)) := by
  let p := Pi.basisFun ℝ (Fin m)
  rw [← LinearMap.det_toMatrix p, map_add, LinearMap.toMatrix_one]
  unfold kernelDet
  congr 2
  ext i j
  simp [p, LinearMap.toMatrix_apply, combine, integrate, Basis.constr_basis]

private theorem action_eq {m : ℕ} (u v : Fin m → C(X, ℝ)) (f : C(X, ℝ)) (y : X) :
    (combine u ((integrate μ v) f)) y = ∫ x, (∑ i, u i y * v i x) * f x ∂μ := by
  simp only [combine, Basis.constr_apply_fintype, Basis.equivFun_apply, Pi.basisFun_repr,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  simp only [integrate, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · congr 1 with i
    rw [integral_const_mul, mul_comm]
  · exact fun i _ => (integrable_product μ (v i) f).const_mul (u i y)

theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by
  intro X _ _ _ _ μ _ m n u v u' v' h
  rw [det_eq, det_eq]
  apply det_factorization
  ext f y
  change (combine u ((integrate μ v) f)) y = (combine u' ((integrate μ v') f)) y
  rw [action_eq, action_eq]
  simp_rw [h]

end
