import OMAStatements.S_mo_363036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  refine ⟨Metric.sphere (0 : ℝ) 1, inferInstance, ⟨⟨1, by simp⟩⟩, isCompact_univ,
    fun x => ⟨-x.1, by
      have h := x.2
      rw [mem_sphere_zero_iff_norm] at h ⊢
      rw [norm_neg]
      exact h⟩, ?_, ?_⟩
  · exact Continuous.subtype_mk continuous_subtype_val.neg _
  · intro x hx
    have h1 : -x.1 = x.1 := congrArg Subtype.val hx
    have h2 : x.1 = 0 := by linarith
    have h3 := x.2
    rw [mem_sphere_zero_iff_norm, h2, norm_zero] at h3
    exact zero_ne_one h3
