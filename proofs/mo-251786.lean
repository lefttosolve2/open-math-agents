import OMAStatements.S_mo_251786
import Mathlib
open OMA.S_mo_251786
private lemma compactR (x y : H) : IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := by
  change IsCompactOperator ((fun c : ℂ => c • x) ∘ (innerSL ℂ y : H →L[ℂ] ℂ))
  apply IsCompactOperator.comp_clm
  use (fun c : ℂ => c • x) '' Metric.closedBall 0 1
  exact ⟨(isCompact_closedBall _ _).image (by fun_prop), Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 zero_lt_one) (fun z hz => ⟨z, hz, rfl⟩)⟩
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_251786.main := by
  intro T j _ hT hj D hD _ v w hv hw ho
  let R (x y : H) : T := ⟨InnerProductSpace.rankOne ℂ x y, hT _ (compactR x y)⟩
  have hr (x y : H) : j (R x y) = 0 := (hj _).2 (compactR x y)
  have hs (x y : H) : star (R x y) = R y x := by
    apply Subtype.ext
    change (InnerProductSpace.rankOne ℂ x y).adjoint = _
    simp [R]
  let Q : T := 1 - R v v
  have hQ : star Q = Q := by simp [Q, hs]
  let F := Q * D * Q
  have hF : star F = F := by simp [F, star_mul, hQ, hD.star_eq, mul_assoc]
  have hqv : (Q : Op) v = 0 := by
    change v - InnerProductSpace.rankOne ℂ v v v = 0
    simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hv]
  have hf : (F : Op) v = 0 := by
    change (Q : Op) ((D : Op) ((Q : Op) v)) = 0
    simp [hqv]
  have hjF : j F = j D := by simp [F, Q, hr]
  refine ⟨F + R v v, F + R w v + R v w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [isSelfAdjoint_iff, hF, hs]
  · simp only [isSelfAdjoint_iff, star_add, hF, hs]
    abel
  · simp [hjF, hr]
  · simp [hjF, hr]
  · change (F : Op) v + InnerProductSpace.rankOne ℂ v v v = v
    simp [hf, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hv]
  · intro c he
    change (F : Op) v + InnerProductSpace.rankOne ℂ w v v + InnerProductSpace.rankOne ℂ v w v = c • v at he
    simp [hf, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hv, ho] at he
    have hh := congrArg (fun z : H => inner ℂ w z) he
    simp [inner_smul_right, ho, inner_self_eq_norm_sq_to_K, hw] at hh
