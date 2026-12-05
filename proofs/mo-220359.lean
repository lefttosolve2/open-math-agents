import OMAStatements.S_mo_220359

open OMA.S_mo_220359

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  constructor
  · intro u v h
    have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨hu, ?_, mul_div_cancel₀ v hu⟩
    rw [Complex.div_im, ← sub_div]
    apply div_pos _ hn
    linarith
  · intro u τ hu hτ
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    rw [Complex.normSq_apply] at hn
    refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    rw [Complex.mul_im, Complex.mul_re]
    nlinarith [mul_pos hn hτ]
