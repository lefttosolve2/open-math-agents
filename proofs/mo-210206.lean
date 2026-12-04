import OMAStatements.S_mo_210206
import Mathlib

-- Part 1: Basis.constr with constant value 1. Part 2: normalise a vector with r v nonzero.
theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  constructor
  · intro d V _ _ b
    exact ⟨b.constr ℝ (fun _ => (1 : ℝ)), fun i => by simp⟩
  · intro V _ _ r hr
    have : ∃ v, r v ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (LinearMap.ext h)
    obtain ⟨v, hv⟩ := this
    have hw : r ((r v)⁻¹ • v) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
    refine ⟨(r v)⁻¹ • v, hw, fun x => ?_⟩
    refine ⟨⟨x - r x • ((r v)⁻¹ • v), ?_⟩, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, map_smul, hw]; simp
    · simp
    · rintro ⟨z, hz⟩ hx
      apply Subtype.ext
      simp only [] at hx ⊢
      rw [eq_sub_iff_add_eq]
      exact hx.symm
