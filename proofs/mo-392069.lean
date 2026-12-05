import OMAStatements.S_mo_392069
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by
  intro E
  have h0 : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖ = 1 := by
    simp
  have h1 : ‖(EuclideanSpace.single (1 : Fin 4) (1 : ℝ))‖ = 1 := by
    simp
  have hne : (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨(Submodule.span ℝ {(EuclideanSpace.single (0 : Fin 4) (1 : ℝ))}).reflection,
    ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), mem_sphere_zero_iff_norm.mpr h0⟩,
    ⟨EuclideanSpace.single (1 : Fin 4) (1 : ℝ), mem_sphere_zero_iff_norm.mpr h1⟩, ?_, ?_, ?_, ?_⟩
  · exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  · rw [map_neg]
    congr 1
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  · apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
    simp
  · intro h
    have h' : -(EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
        = EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := h
    apply hne
    have h2 : (2 : ℝ) • (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h']
      exact neg_add_cancel _
    rcases smul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact h3
