import OMAStatements.S_mo_501946

/-!
# Proof for MO 501946

Factors the finite-rank kernel matrices `(∫ v i x * u j x ∂μ)` and `(∫ v' i x * u' j x ∂μ)`
through a common basis `b` of `span ℝ (range u ∪ range u') ⊆ C(X, ℝ)` and applies
`Matrix.det_one_add_mul_comm` (`det (1 + A * B) = det (1 + B * A)`).
-/

open MeasureTheory

private noncomputable def matA {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m d : ℕ} (μ : Measure X) {S : Submodule ℝ C(X, ℝ)} (b : Module.Basis (Fin d) ℝ S)
    (v : Fin m → C(X, ℝ)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i r => ∫ x, v i x * (b r).1 x ∂μ

private noncomputable def matB {X : Type*} [TopologicalSpace X]
    {m d : ℕ} (S : Submodule ℝ C(X, ℝ)) (b : Module.Basis (Fin d) ℝ S)
    (u : Fin m → C(X, ℝ)) (hu : ∀ j, u j ∈ S) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun r j => b.repr ⟨u j, hu j⟩ r

private lemma integrable_cont_mul {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f g : C(X, ℝ)) : Integrable (fun x => f x * g x) μ :=
  (f.continuous.mul g.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma matA_mul_matB {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {m d : ℕ} (S : Submodule ℝ C(X, ℝ)) (b : Module.Basis (Fin d) ℝ S)
    (u v : Fin m → C(X, ℝ)) (hu : ∀ j, u j ∈ S) :
    matA μ b v * matB S b u hu = Matrix.of fun i j => ∫ x, v i x * u j x ∂μ := by
  ext i j
  simp only [matA, matB, Matrix.mul_apply, Matrix.of_apply]
  have hint : ∀ r : Fin d,
      Integrable (fun x => (v i x * (b r).1 x) * b.repr ⟨u j, hu j⟩ r) μ :=
    fun r => (integrable_cont_mul μ (v i) (b r).1).mul_const _
  calc
    ∑ r : Fin d, (∫ x, v i x * (b r).1 x ∂μ) * b.repr ⟨u j, hu j⟩ r
        = ∑ r : Fin d, ∫ x, (v i x * (b r).1 x) * b.repr ⟨u j, hu j⟩ r ∂μ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          exact (integral_mul_const _ _).symm
    _ = ∫ x, ∑ r : Fin d, (v i x * (b r).1 x) * b.repr ⟨u j, hu j⟩ r ∂μ :=
          (integral_finsetSum Finset.univ fun r _ => hint r).symm
    _ = ∫ x, v i x * u j x ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          have hsum := congrArg (fun w : S => w.1 x) (b.sum_repr ⟨u j, hu j⟩)
          simp only [Submodule.coe_sum, SetLike.val_smul, ContinuousMap.coe_sum,
            ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
          calc
            ∑ r : Fin d, (v i x * (b r).1 x) * b.repr ⟨u j, hu j⟩ r
                = v i x * ∑ r : Fin d, b.repr ⟨u j, hu j⟩ r * (b r).1 x := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  ring
            _ = v i x * u j x := by rw [hsum]

private lemma matB_mul_matA {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {m d : ℕ} (S : Submodule ℝ C(X, ℝ)) (b : Module.Basis (Fin d) ℝ S)
    (u v : Fin m → C(X, ℝ)) (hu : ∀ i, u i ∈ S) :
    matB S b u hu * matA μ b v =
      Matrix.of fun r s =>
        ∫ x, b.coord r ⟨∑ i, v i x • u i,
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)⟩ * (b s).1 x ∂μ := by
  ext r s
  simp only [matB, matA, Matrix.mul_apply, Matrix.of_apply]
  have hint : ∀ i : Fin m,
      Integrable (fun x => b.repr ⟨u i, hu i⟩ r * (v i x * (b s).1 x)) μ :=
    fun i => (integrable_cont_mul μ (v i) (b s).1).const_mul _
  calc
    ∑ i : Fin m, b.repr ⟨u i, hu i⟩ r * ∫ x, v i x * (b s).1 x ∂μ
        = ∑ i : Fin m, ∫ x, b.repr ⟨u i, hu i⟩ r * (v i x * (b s).1 x) ∂μ := by
          refine Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    _ = ∫ x, ∑ i : Fin m, b.repr ⟨u i, hu i⟩ r * (v i x * (b s).1 x) ∂μ :=
          (integral_finsetSum Finset.univ fun i _ => hint i).symm
    _ = ∫ x, b.coord r ⟨∑ i, v i x • u i,
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)⟩ * (b s).1 x ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          have hlin :
              b.coord r ⟨∑ i, v i x • u i,
                Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)⟩ =
                ∑ i : Fin m, v i x * b.repr ⟨u i, hu i⟩ r := by
            have hsub :
                (⟨∑ i, v i x • u i,
                  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)⟩ : S) =
                  ∑ i : Fin m, v i x • (⟨u i, hu i⟩ : S) := by
              ext y
              simp
            rw [hsub, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul, Module.Basis.coord_apply]
          dsimp only
          rw [hlin, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by
  intro X _ _ _ _ μ _ m n u v u' v' hker
  let S : Submodule ℝ C(X, ℝ) := Submodule.span ℝ (Set.range u ∪ Set.range u')
  have hfin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range u'))
  let b : Module.Basis (Fin (Module.finrank ℝ S)) ℝ S := Module.finBasis ℝ S
  have hu : ∀ i, u i ∈ S := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hu' : ∀ i, u' i ∈ S := fun i => Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hBA : matB S b u hu * matA μ b v = matB S b u' hu' * matA μ b v' := by
    rw [matB_mul_matA μ S b u v hu, matB_mul_matA μ S b u' v' hu']
    ext r s
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hpt :
        (⟨∑ i, v i x • u i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)⟩ : S) =
          ⟨∑ i, v' i x • u' i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu' i)⟩ := by
      ext y
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      simpa only [mul_comm] using hker x y
    dsimp only
    rw [hpt]
  dsimp [OMA.S_mo_501946.kernelDet]
  rw [← matA_mul_matB μ S b u v hu, ← matA_mul_matB μ S b u' v' hu']
  rw [Matrix.det_one_add_mul_comm (matA μ b v) (matB S b u hu)]
  rw [Matrix.det_one_add_mul_comm (matA μ b v') (matB S b u' hu')]
  rw [hBA]
