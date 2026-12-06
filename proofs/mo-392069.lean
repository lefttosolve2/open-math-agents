import OMAStatements.S_mo_392069

namespace OMA.X_mo_392069

/-- Euclidean four-space. -/
abbrev E := EuclideanSpace ℝ (Fin 4)

lemma key : ∃ (A : E ≃ₗᵢ[ℝ] E) (b x : Metric.sphere (0 : E) 1),
      A (b : E) = (b : E) ∧ A (-(b : E)) = -(b : E) ∧
      A (x : E) = -(x : E) ∧ -(x : E) ≠ (x : E) := by
  have hb : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E)‖ = 1 := by simp
  have hx : ‖(EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : E)‖ = 1 := by simp
  have hbmem : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E) ∈
      (ℝ ∙ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E)) := Submodule.mem_span_singleton_self _
  have hxmem : (EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : E) ∈
      (ℝ ∙ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_single_left]
  refine ⟨(ℝ ∙ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E)).reflection,
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr hb⟩,
    ⟨EuclideanSpace.single 1 1, mem_sphere_zero_iff_norm.mpr hx⟩, ?_, ?_, ?_, ?_⟩
  · exact Submodule.reflection_mem_subspace_eq_self hbmem
  · show (ℝ ∙ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E)).reflection (-(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E)) = -(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E)
    rw [map_neg, Submodule.reflection_mem_subspace_eq_self hbmem]
  · exact Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hxmem
  · intro h
    have h' : -(EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : E) = EuclideanSpace.single 1 1 := h
    have h2 := congrArg (fun v : E => v 1) h'
    simp at h2
    linarith

end OMA.X_mo_392069

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := OMA.X_mo_392069.key
