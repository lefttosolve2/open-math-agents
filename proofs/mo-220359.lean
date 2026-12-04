import OMAStatements.S_mo_220359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨?_, ?_⟩
  · intro u v h
    have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨hu, ?_, ?_⟩
    · rw [Complex.div_im, ← sub_div]
      exact div_pos (by linarith) hn
    · field_simp
  · intro u τ hu hτ
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    rw [Complex.normSq_apply] at hn
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_re, Complex.mul_im]
      have e : u.re * (u.re * τ.im + u.im * τ.re) - u.im * (u.re * τ.re - u.im * τ.im)
          = (u.re * u.re + u.im * u.im) * τ.im := by ring
      rw [e]
      exact mul_pos hn hτ
    · exact mul_div_cancel_left₀ τ hu
