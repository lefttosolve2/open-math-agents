import OMAStatements.S_mo_257283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  have hcont : Continuous (OMA.S_mo_257283.outputNorm A) := by
    unfold OMA.S_mo_257283.outputNorm
    fun_prop
  have hS : {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} = Metric.closedBall 0 b := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  have hcomp : IsCompact {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
    rw [hS]; exact isCompact_closedBall 0 b
  have h0mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
    simpa using hb
  obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn ⟨0, h0mem⟩ hcont.continuousOn
  refine ⟨x₀, hx₀, ?_⟩
  have hconn : IsPreconnected {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
    rw [hS]; exact (convex_closedBall 0 b).isPreconnected
  have h0 : OMA.S_mo_257283.outputNorm A 0 = 0 := by
    simp [OMA.S_mo_257283.outputNorm]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, isMaxOn_iff.mp hmax x hx⟩
    unfold OMA.S_mo_257283.outputNorm
    exact Finset.sum_nonneg (fun i _ => norm_nonneg _)
  · have h := hconn.intermediate_value h0mem hx₀ hcont.continuousOn
    rwa [h0] at h
