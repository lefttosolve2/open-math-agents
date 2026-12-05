import OMAStatements.S_mo_392069
open OMA.S_mo_392069
namespace OMAAux_S_mo_392069

theorem main_aux :
    let E := EuclideanSpace ℝ (Fin 4)
    ∃ (A : E ≃ₗᵢ[ℝ] E) (b x : Metric.sphere (0 : E) 1),
      A (b : E) = (b : E) ∧ A (-(b : E)) = -(b : E) ∧
      A (x : E) = -(x : E) ∧ -(x : E) ≠ (x : E)  := by
  intro E
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  have h0 : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [e0]
  have h1 : e1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [e1]
  let A := ((ℝ ∙ e1)ᗮ).reflection
  have hA0 : A e0 = e0 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e0, e1, EuclideanSpace.inner_single_left]
  have hA1 : A e1 = -e1 := Submodule.reflection_orthogonalComplement_singleton_eq_neg e1
  refine ⟨A, ⟨e0, h0⟩, ⟨e1, h1⟩, hA0, ?_, hA1, ?_⟩
  · show A (-e0) = -e0
    rw [map_neg, hA0]
  · show -e1 ≠ e1
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    simp [e1] at this
    norm_num at this
end OMAAux_S_mo_392069

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by exact @OMAAux_S_mo_392069.main_aux
