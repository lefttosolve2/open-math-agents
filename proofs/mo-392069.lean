import OMAStatements.S_mo_392069
import Mathlib

open Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by
  intro E
  have nb : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [EuclideanSpace.norm_single]; simp
  have nx : ‖(EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [EuclideanSpace.norm_single]; simp
  have hb : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) ∈
      (ℝ ∙ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
    simp
  refine ⟨(ℝ ∙ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection,
    ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp [nb]⟩,
    ⟨EuclideanSpace.single (1 : Fin 4) (1 : ℝ), by simp [nx]⟩, ?_, ?_, ?_, ?_⟩
  · exact Submodule.reflection_mem_subspace_eq_self hb
  · exact Submodule.reflection_mem_subspace_eq_self (neg_mem hb)
  · exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  · intro h
    have h' : -(EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) =
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := h
    have h3 : (EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) +
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ) = 0 := by
      nth_rewrite 1 [← h']
      exact neg_add_cancel _
    have h4 : (2 : ℝ) • (EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) = 0 := by
      rw [two_smul]; exact h3
    have h2 := (smul_eq_zero.mp h4).resolve_left (by norm_num)
    rw [h2] at nx
    simp at nx
