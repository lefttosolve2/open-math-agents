import OMAStatements.S_mo_74007
import Mathlib

-- Problem: mo-74007
-- Upstream: https://mathoverflow.net/questions/74007
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_74007

open scoped TensorProduct
open InnerProductSpace UniformSpace

theorem wcg_of_dense {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : H →L[ℝ] E) (hf : DenseRange f) :
    OMA.S_mo_74007.WeaklyCompactlyGenerated E := by
  let B : Set H := Metric.closedBall 0 1
  refine ⟨f '' B, ?_, ?_⟩
  · let g : WeakDual ℝ H → WeakSpace ℝ E :=
      fun d => toWeakSpace ℝ E (f ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual d)))
    have hg : Continuous g := by
      apply WeakBilin.continuous_of_continuous_eval
      intro l
      let v := (InnerProductSpace.toDual ℝ H).symm (l.comp f)
      have hv : InnerProductSpace.toDual ℝ H v = l.comp f :=
        LinearIsometryEquiv.apply_symm_apply _ _
      convert WeakDual.eval_continuous (𝕜 := ℝ) v using 1
      ext d
      change l (f ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual d))) = d v
      rw [← ContinuousLinearMap.comp_apply, ← hv, InnerProductSpace.toDual_apply_apply,
        real_inner_comm, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
    have heq : toWeakSpace ℝ E '' (f '' B) =
        g '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) 1) := by
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H z), ?_, ?_⟩
        · change (InnerProductSpace.toDual ℝ H z) ∈ Metric.closedBall (0 : StrongDual ℝ H) 1
          simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
        · simp [g]
      · rintro ⟨d, hd, rfl⟩
        refine ⟨f ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual d)), ⟨_, ?_, rfl⟩, rfl⟩
        change WeakDual.toStrongDual d ∈ Metric.closedBall (0 : StrongDual ℝ H) 1 at hd
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hd
    rw [heq]
    exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) 1).image hg
  · have hB : Submodule.span ℝ B = ⊤ := by
      apply Submodule.eq_top_of_nonempty_interior'
      refine ⟨0, interior_mono (Submodule.subset_span (R := ℝ) (s := B)) ?_⟩
      apply Metric.ball_subset_interior_closedBall
      simp
    change Dense (↑(Submodule.span ℝ (⇑f.toLinearMap '' B)) : Set E)
    rw [Submodule.span_image, hB, Submodule.map_top]
    exact hf

noncomputable def rankMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H ⊗[ℝ] H →ₗ[ℝ] (H →L[ℝ] H) :=
  TensorProduct.lift
    { toFun := fun x => (rankOne ℝ x).toLinearMap
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r x; ext z; simp }

theorem rankMap_tmul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : rankMap H (x ⊗ₜ[ℝ] y) = rankOne ℝ x y := by
  rfl

theorem rankMap_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t : H ⊗[ℝ] H) (w z : H) :
    inner ℝ w (rankMap H t z) = inner ℝ (w ⊗ₜ[ℝ] z) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [rankMap_tmul, rankOne_apply, inner_smul_right, TensorProduct.inner_tmul,
      real_inner_comm y z]
    simp [mul_comm]
  | add x y hx hy => simp [hx, hy, inner_add_right]

theorem rankMap_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t : H ⊗[ℝ] H) : ‖rankMap H t‖ ≤ ‖t‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have h := norm_inner_le_norm (𝕜 := ℝ) ((rankMap H t z) ⊗ₜ[ℝ] z) t
  rw [← rankMap_inner, real_inner_self_eq_norm_sq, TensorProduct.norm_tmul,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  by_cases hz : ‖rankMap H t z‖ = 0
  · rw [hz]; positivity
  · have hp : 0 < ‖rankMap H t z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [h]


theorem rankMap_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t : H ⊗[ℝ] H) :
    rankMap H t ∈ Submodule.span ℝ (Set.range fun xy : H × H => rankOne ℝ xy.2 xy.1) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [rankMap_tmul]
    exact Submodule.subset_span ⟨(y, x), rfl⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem wcg_rank_closure (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    OMA.S_mo_74007.WeaklyCompactlyGenerated
      ((Submodule.span ℝ (Set.range fun xy : H × H => rankOne ℝ xy.2 xy.1)).topologicalClosure) := by
  let S := Submodule.span ℝ (Set.range fun xy : H × H => rankOne ℝ xy.2 xy.1)
  let P := S.topologicalClosure
  change OMA.S_mo_74007.WeaklyCompactlyGenerated P
  have : IsClosed (P : Set (H →L[ℝ] H)) := Submodule.isClosed_topologicalClosure S
  let : CompleteSpace P := IsClosed.completeSpace_coe
  let f : H ⊗[ℝ] H →L[ℝ] P :=
    ((rankMap H).mkContinuous 1 (fun t => by simpa using rankMap_bound t)).codRestrict P
      (fun t => Submodule.le_topologicalClosure S (rankMap_mem t))
  let e : H ⊗[ℝ] H →L[ℝ] Completion (H ⊗[ℝ] H) := Completion.toComplL
  let g := f.extend e
  have hg (t : H ⊗[ℝ] H) : g (e t) = f t :=
    f.extend_eq Completion.denseRange_coe (Completion.isUniformInducing_coe _) t
  apply wcg_of_dense g
  intro x
  rw [closure_subtype, ← Set.range_comp]
  let m : Completion (H ⊗[ℝ] H) →ₗ[ℝ] (H →L[ℝ] H) := P.subtype.comp g.toLinearMap
  change (x : H →L[ℝ] H) ∈ closure (↑m.range : Set (H →L[ℝ] H))
  rw [← Submodule.topologicalClosure_coe]
  have hS : S ≤ m.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    refine ⟨e (y ⊗ₜ[ℝ] x), ?_⟩
    change (g (e (y ⊗ₜ[ℝ] x)) : H →L[ℝ] H) = rankOne ℝ y x
    rw [hg]
    exact rankMap_tmul y x
  exact Submodule.topologicalClosure_mono hS x.property

end OMA.Aux_mo_74007

theorem OMA.solution : type_of% @OMA.S_mo_74007.main := by
  intro Γ _
  exact OMA.Aux_mo_74007.wcg_rank_closure (OMA.S_mo_74007.HilbertL2 Γ)
