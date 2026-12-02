import OMAStatements.S_mo_257283
import Mathlib

open OMA.S_mo_257283

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  have hS : {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} = Metric.closedBall 0 b := by
    ext x
    simp [mem_closedBall_zero_iff]
  have hcont : Continuous (outputNorm A) := by
    unfold outputNorm
    refine continuous_finset_sum _ fun i _ => ?_
    have hlin : Continuous (fun x : EuclideanSpace ℂ (Fin n) => (A.mulVec (WithLp.ofLp x)) i) :=
      (LinearMap.proj i ∘ₗ A.mulVecLin ∘ₗ
        (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap).continuous_of_finiteDimensional
    exact hlin.norm
  have h0 : outputNorm A 0 = 0 := by simp [outputNorm]
  have hnn : ∀ x, 0 ≤ outputNorm A x := fun x => Finset.sum_nonneg fun i _ => norm_nonneg _
  simp only [hS]
  have h0S : (0 : EuclideanSpace ℂ (Fin n)) ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) b :=
    Metric.mem_closedBall_self hb
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) b).exists_isMaxOn
    ⟨0, h0S⟩ hcont.continuousOn
  refine ⟨x₀, mem_closedBall_zero_iff.1 hx₀, ?_⟩
  apply Set.Subset.antisymm
  · rintro t ⟨x, hx, rfl⟩
    exact ⟨hnn x, hmax hx⟩
  · have hpre : IsPreconnected (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) b) :=
      (convex_closedBall 0 b).isPreconnected
    have h1 := hpre.intermediate_value h0S hx₀ hcont.continuousOn
    rwa [h0] at h1
