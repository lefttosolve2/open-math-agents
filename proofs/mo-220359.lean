import OMAStatements.S_mo_220359

-- Problem: space of stability condition for an elliptic curve
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_220359.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨fun u v h => ?_, fun u τ hu hτ => ?_⟩
  · have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    have hpos : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨hu, ?_, by field_simp⟩
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ hpos
    have e : v.im * u.re - v.re * u.im = u.re * v.im - u.im * v.re := by ring
    rw [e]
    exact h
  · have hpos : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨?_, by field_simp⟩
    have e : u.re * (u * τ).im - u.im * (u * τ).re = Complex.normSq u * τ.im := by
      rw [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
      ring
    rw [e]
    exact mul_pos hpos hτ
