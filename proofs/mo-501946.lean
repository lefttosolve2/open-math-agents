import OMAStatements.S_mo_501946

namespace OMA.P_mo_501946

open OMA.S_mo_501946 MeasureTheory
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_501946.main := by
  intro X _ _ _ _ μ _ m n u v u' v' hkern
  -- Weinstein-Aronszajn: det (1 + A * B) = det (1 + B * A) for any rectangular matrices A, B
  have hwa : ∀ {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (A : Matrix p q ℝ) (B : Matrix q p ℝ),
      (1 + A * B).det = (1 + B * A).det := by
    intro p q _ _ _ _ A B
    let L : Matrix (p ⊕ q) (p ⊕ q) ℝ := Matrix.fromBlocks 1 A 0 1
    let M : Matrix (p ⊕ q) (p ⊕ q) ℝ := Matrix.fromBlocks 1 (-A) B 1
    have hLdet : L.det = 1 := by
      simp [L]
    have hLM : L * M = Matrix.fromBlocks (1 + A * B) 0 B 1 := by
      simp [L, M, Matrix.fromBlocks_multiply, Matrix.mul_neg]
    have hML : M * L = Matrix.fromBlocks 1 0 B (1 + B * A) := by
      simp [L, M, Matrix.fromBlocks_multiply, add_comm]
    have h1 : (L * M).det = (1 + A * B).det := by
      rw [hLM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    have h2 : (M * L).det = (1 + B * A).det := by
      rw [hML, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    rw [← h1, ← h2, Matrix.det_mul, Matrix.det_mul, mul_comm]
  -- Define finite-dimensional subspace W spanned by u and u'
  let W : Submodule ℝ C(X, ℝ) := Submodule.span ℝ (Set.range u ∪ Set.range u')
  have hfinW : FiniteDimensional ℝ W := by
    have hfin : (Set.range u ∪ Set.range u').Finite :=
      (Set.finite_range u).union (Set.finite_range u')
    exact FiniteDimensional.span_of_finite ℝ hfin
  let _ : FiniteDimensional ℝ W := hfinW
  let d := Module.finrank ℝ W
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  -- Helper: any continuous function on compact X is integrable wrt finite measure μ
  have hint : ∀ f : C(X, ℝ), Integrable f μ := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  -- Define the operator K : W →ₗ[ℝ] W using (u, v) and show it equals the one using (u', v')
  have hu_mem : ∀ i : Fin m, u i ∈ W := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hu'_mem : ∀ j : Fin n, u' j ∈ W := fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  let U : (Fin m → ℝ) →ₗ[ℝ] W :=
    { toFun := fun c => ∑ i : Fin m, c i • ⟨u i, hu_mem i⟩
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let V : W →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w i => ∫ x, v i x * w.1 x ∂μ
      map_add' := fun w₁ w₂ => by
        funext i
        simp only [Submodule.coe_add, ContinuousMap.add_apply, mul_add, Pi.add_apply]
        exact integral_add (hint (v i * w₁.1)) (hint (v i * w₂.1))
      map_smul' := fun r w => by
        funext i
        simp only [SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul, Pi.smul_apply,
          RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1
        funext x
        ring }
  let U' : (Fin n → ℝ) →ₗ[ℝ] W :=
    { toFun := fun c => ∑ j : Fin n, c j • ⟨u' j, hu'_mem j⟩
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let V' : W →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w j => ∫ x, v' j x * w.1 x ∂μ
      map_add' := fun w₁ w₂ => by
        funext j
        simp only [Submodule.coe_add, ContinuousMap.add_apply, mul_add, Pi.add_apply]
        exact integral_add (hint (v' j * w₁.1)) (hint (v' j * w₂.1))
      map_smul' := fun r w => by
        funext j
        simp only [SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul, Pi.smul_apply,
          RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1
        funext x
        ring }
  have hcomp_eq : U.comp V = U'.comp V' := by
    ext w y
    have h1 : (U (V w)).1 y = ∫ x, (∑ i : Fin m, u i y * v i x) * w.1 x ∂μ := by
      have hsum : (U (V w)).1 y = ∑ i : Fin m, ∫ x, u i y * (v i x * w.1 x) ∂μ := by
        have h0 : (U (V w)).1 y = ∑ i : Fin m, u i y * ∫ x, v i x * w.1 x ∂μ := by
          simp only [U, V, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, SetLike.val_smul,
            ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_comm]
        rw [h0]
        refine Finset.sum_congr rfl fun i _ => (integral_const_mul (u i y) _).symm
      rw [hsum]
      have hint_i : ∀ i ∈ Finset.univ, Integrable (fun x => u i y * (v i x * w.1 x)) μ :=
        fun i _ => (hint (v i * w.1)).const_mul (u i y)
      rw [← integral_finsetSum Finset.univ hint_i]
      congr 1
      funext x
      simp_rw [Finset.sum_mul, mul_assoc]
    have h2 : (U' (V' w)).1 y = ∫ x, (∑ j : Fin n, u' j y * v' j x) * w.1 x ∂μ := by
      have hsum : (U' (V' w)).1 y = ∑ j : Fin n, ∫ x, u' j y * (v' j x * w.1 x) ∂μ := by
        have h0 : (U' (V' w)).1 y = ∑ j : Fin n, u' j y * ∫ x, v' j x * w.1 x ∂μ := by
          simp only [U', V', LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, SetLike.val_smul,
            ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_comm]
        rw [h0]
        refine Finset.sum_congr rfl fun j _ => (integral_const_mul (u' j y) _).symm
      rw [hsum]
      have hint_j : ∀ j ∈ Finset.univ, Integrable (fun x => u' j y * (v' j x * w.1 x)) μ :=
        fun j _ => (hint (v' j * w.1)).const_mul (u' j y)
      rw [← integral_finsetSum Finset.univ hint_j]
      congr 1
      funext x
      simp_rw [Finset.sum_mul, mul_assoc]
    change (U (V w)).1 y = (U' (V' w)).1 y
    rw [h1, h2]
    congr 1
    funext x
    rw [hkern x y]
  -- Convert to matrices in bases Pi.basisFun and b
  let bm := Pi.basisFun ℝ (Fin m)
  let bn := Pi.basisFun ℝ (Fin n)
  let MU : Matrix (Fin d) (Fin m) ℝ := LinearMap.toMatrix bm b U
  let MV : Matrix (Fin m) (Fin d) ℝ := LinearMap.toMatrix b bm V
  let MU' : Matrix (Fin d) (Fin n) ℝ := LinearMap.toMatrix bn b U'
  let MV' : Matrix (Fin n) (Fin d) ℝ := LinearMap.toMatrix b bn V'
  have hMVU : MV * MU = Matrix.of fun i j => ∫ x, v i x * u j x ∂μ := by
    rw [← LinearMap.toMatrix_comp bm b bm]
    ext i j
    simp [bm, U, V, Pi.single_apply]
  have hMVU' : MV' * MU' = Matrix.of fun i j => ∫ x, v' i x * u' j x ∂μ := by
    rw [← LinearMap.toMatrix_comp bn b bn]
    ext i j
    simp [bn, U', V', Pi.single_apply]
  have hMUV_eq : MU * MV = MU' * MV' := by
    rw [← LinearMap.toMatrix_comp b bm b, ← LinearMap.toMatrix_comp b bn b, hcomp_eq]
  unfold kernelDet
  rw [← hMVU, ← hMVU', hwa MV MU, hMUV_eq, hwa MU' MV']

end OMA.P_mo_501946

theorem OMA.solution : type_of% @OMA.S_mo_501946.main :=
  OMA.P_mo_501946.solution
