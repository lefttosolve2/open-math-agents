import OMAStatements.S_mo_181400
import Mathlib

/-!
(1) The adjoint identity turns the inner product with (i† i) w into the inner product of the
images under i. (2) is Mathlib's characterisation of isometries by i† i = 1. (3) If i preserved
all inner products it would be an isometry, so its range would be closed (V is complete); being
also dense, the range would be everything, contradicting non-surjectivity.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_181400.main := by
  intro V H _ _ _ _ _ _ i hd
  refine ⟨fun u du => ?_, (i.isometry_iff_adjoint_comp_self).symm, fun hns => ?_⟩
  · simp only [OMA.S_mo_181400.weakTimeDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
  · by_contra hne
    have h1 : ∀ x y : V, ⟪i x, i y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
      by_contra h
      exact hne ⟨x, y, h⟩
    have hiso : Isometry i := (i.isometry_iff_adjoint_comp_self).mpr
      ((i.inner_map_map_iff_adjoint_comp_self).mp h1)
    have hcl : IsClosed (Set.range i) := hiso.isClosedEmbedding.isClosed_range
    apply hns
    rw [← Set.range_eq_univ, ← hd.closure_range, hcl.closure_eq]
