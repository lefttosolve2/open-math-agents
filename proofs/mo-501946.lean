import OMAStatements.S_mo_501946
open OMA.S_mo_501946
open MeasureTheory
namespace OMAAux_S_mo_501946
open MeasureTheory
theorem main_aux : ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (m n : ℕ)
    (u v : Fin m → C(X, ℝ)) (u' v' : Fin n → C(X, ℝ)),
    (∀ x y, ∑ i, u i y * v i x = ∑ i, u' i y * v' i x) →
    kernelDet μ u v = kernelDet μ u' v'  := by
  intro X _ _ _ _ μ _ m n u v u' v' h
  have hint : ∀ f : C(X, ℝ), Integrable f μ := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set W : Submodule ℝ C(X, ℝ) := Submodule.span ℝ (Set.range u ∪ Set.range u') with hW
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range u'))
  let b := Module.finBasis ℝ W
  let L : C(X, ℝ) → (C(X, ℝ) →ₗ[ℝ] ℝ) := fun g =>
    { toFun := fun w => ∫ x, g x * w x ∂μ
      map_add' := fun w1 w2 => by
        have e : ∀ x, g x * (w1 + w2) x = (g * w1) x + (g * w2) x := fun x => by
          simp [mul_add]
        simp only [e]
        exact integral_add (hint _) (hint _)
      map_smul' := fun c w => by
        have e : ∀ x, g x * (c • w) x = c • (g x * w x) := fun x => by
          simp [mul_left_comm]
        simp only [e]
        exact integral_smul c _ }
  have main : ∀ (m : ℕ) (u v : Fin m → C(X, ℝ)) (hu : ∀ i, u i ∈ W),
      ∃ T : W →ₗ[ℝ] W, (∀ w : W, ∀ y : X, (T w : C(X, ℝ)) y = ∫ x, (∑ i, u i y * v i x) * (w : C(X, ℝ)) x ∂μ)
        ∧ kernelDet μ u v = (1 + LinearMap.toMatrix b b T).det := by
    intro m u v hu
    let U : W →ₗ[ℝ] W := ∑ i, ((L (v i)).comp W.subtype).smulRight (⟨u i, hu i⟩ : W)
    refine ⟨U, ?_, ?_⟩
    · intro w y
      have e1 : (U w : C(X, ℝ)) = ∑ i, (∫ x, v i x * (w : C(X, ℝ)) x ∂μ) • u i := by
        simp [U, L, LinearMap.sum_apply]
      rw [e1]
      have e2 : ∀ x, (∑ i, u i y * v i x) * (w : C(X, ℝ)) x
          = ∑ i, u i y * (v i * (w : C(X, ℝ))) x := fun x => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
      simp only [e2]
      rw [integral_finsetSum _ (fun i _ => (hint _).const_mul _)]
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, mul_comm]
      rfl
    · let P : Matrix (Fin (Module.finrank ℝ W)) (Fin m) ℝ := Matrix.of fun k j => b.repr ⟨u j, hu j⟩ k
      let Q : Matrix (Fin m) (Fin (Module.finrank ℝ W)) ℝ := Matrix.of fun i k => L (v i) (b k : C(X, ℝ))
      have e1 : LinearMap.toMatrix b b U = P * Q := by
        ext k l
        rw [LinearMap.toMatrix_apply, Matrix.mul_apply]
        simp only [U, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
          Submodule.subtype_apply, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, P, Q, Matrix.of_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : (Matrix.of fun i j => ∫ x, v i x * u j x ∂μ : Matrix (Fin m) (Fin m) ℝ) = Q * P := by
        ext i j
        rw [Matrix.mul_apply, Matrix.of_apply]
        show L (v i) (u j) = _
        have hs := b.sum_repr ⟨u j, hu j⟩
        have hs' : (u j) = ∑ k, b.repr ⟨u j, hu j⟩ k • (b k : C(X, ℝ)) := by
          have := congrArg W.subtype hs
          simpa only [map_sum, map_smul, Submodule.subtype_apply] using this.symm
        conv_lhs => rw [hs']
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      unfold kernelDet
      rw [e1, e2, Matrix.det_one_add_mul_comm]
  obtain ⟨T, hT, d⟩ := main m u v (fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  obtain ⟨T', hT', d'⟩ := main n u' v' (fun i => Submodule.subset_span (Or.inr ⟨i, rfl⟩))
  have : T = T' := by
    refine LinearMap.ext fun w => Subtype.ext (ContinuousMap.ext fun y => ?_)
    rw [hT, hT']
    simp only [h]
  rw [d, d', this]
end OMAAux_S_mo_501946

theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by exact @OMAAux_S_mo_501946.main_aux
