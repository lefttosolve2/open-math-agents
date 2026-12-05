import OMAStatements.S_mo_392069
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 4)
  let u : E := EuclideanSpace.single 0 1
  let v : E := EuclideanSpace.single 1 1
  have hu : ‖u‖ = 1 := by
    exact (EuclideanSpace.norm_single (𝕜 := ℝ) (ι := Fin 4) 0 1).trans (by norm_num)
  have hv : ‖v‖ = 1 := by
    exact (EuclideanSpace.norm_single (𝕜 := ℝ) (ι := Fin 4) 1 1).trans (by norm_num)
  let W : Submodule ℝ E := ℝ ∙ u
  have huW : u ∈ W := Submodule.mem_span_singleton_self u
  have hvW : v ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_smul_right]
    change a * inner ℝ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0
    rw [EuclideanSpace.inner_single_left]
    simp
  refine ⟨W.reflection, ⟨u, by simpa using hu⟩, ⟨v, by simpa using hv⟩, ?_, ?_, ?_, ?_⟩
  · exact Submodule.reflection_mem_subspace_eq_self huW
  · exact Submodule.reflection_mem_subspace_eq_self (W.neg_mem huW)
  · exact Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hvW
  · change -v ≠ v
    intro h
    have hh : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      exact (congrArg (fun z : E => z + v) h).symm.trans (neg_add_cancel v)
    have he : v = 0 := (smul_eq_zero.mp hh).resolve_left (by norm_num)
    simp [he] at hv
