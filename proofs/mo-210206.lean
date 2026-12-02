import OMAStatements.S_mo_210206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  refine ⟨?_, ?_⟩
  · intro d V _ _ b
    refine ⟨b.constr ℝ (fun _ => (1 : ℝ)), ?_⟩
    intro i
    simp [Module.Basis.constr_basis]
  · intro V _ _ r hr
    have hv : ∃ v : V, r v ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hv
    have hw : r ((r v)⁻¹ • v) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
    refine ⟨(r v)⁻¹ • v, hw, ?_⟩
    intro x
    have hz : x - r x • ((r v)⁻¹ • v) ∈ LinearMap.ker r := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
    refine ⟨⟨x - r x • ((r v)⁻¹ • v), hz⟩, ?_, ?_⟩
    · simp
    · intro z' hz'
      apply Subtype.ext
      simp only
      rw [eq_sub_iff_add_eq]
      exact hz'.symm
