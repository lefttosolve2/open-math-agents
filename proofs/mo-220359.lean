import OMAStatements.S_mo_220359

namespace OMA.P_mo_220359

theorem solution : type_of% @OMA.S_mo_220359.main := by
  constructor
  · intro u v hpos
    have hu : u ≠ 0 := by
      rintro rfl
      simp at hpos
    refine ⟨hu, ?_, mul_div_cancel₀ v hu⟩
    rw [Complex.div_im, ← sub_div]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hu)
  · intro u τ hu hτ
    refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    simp only [Complex.mul_re, Complex.mul_im]
    have hnsq : 0 < u.re * u.re + u.im * u.im := by
      simpa [Complex.normSq_apply] using Complex.normSq_pos.mpr hu
    have heq : u.re * (u.re * τ.im + u.im * τ.re) - u.im * (u.re * τ.re - u.im * τ.im) =
        (u.re * u.re + u.im * u.im) * τ.im := by ring
    rw [heq]
    exact mul_pos hnsq hτ

end OMA.P_mo_220359

theorem OMA.solution : type_of% @OMA.S_mo_220359.main :=
  OMA.P_mo_220359.solution
