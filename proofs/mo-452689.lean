import OMAStatements.S_mo_452689
import Mathlib

/-!
Take T the composite of J with its adjoint and L minus the adjoint of J. T is compact as a
compact operator followed by a continuous linear map; the two inner product identities are the
defining property of the adjoint, and the last claim follows by testing against every vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_452689.main := by
  intro H E _ _ _ _ _ _ J hJ
  have hT : ∀ φ ψ : H, inner ℝ ((ContinuousLinearMap.adjoint J).comp J φ) ψ =
      inner ℝ (J φ) (J ψ) := fun φ ψ => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hL : ∀ (e : E) (ψ : H), inner ℝ ((-ContinuousLinearMap.adjoint J) e) ψ =
      - inner ℝ e (J ψ) := fun e ψ => by
    rw [neg_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨(ContinuousLinearMap.adjoint J).comp J, -ContinuousLinearMap.adjoint J,
    by rw [ContinuousLinearMap.coe_comp]; exact hJ.clm_comp _, hT, hL, ?_⟩
  intro h φ hφ
  refine ext_inner_right ℝ fun ψ => ?_
  rw [hφ ψ, inner_add_left, hT, hL, inner_sub_left]
  ring
