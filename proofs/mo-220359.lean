import OMAStatements.S_mo_220359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨?_, ?_⟩
  · intro u v h
    have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨hu, ?_, mul_div_cancel₀ v hu⟩
    rw [Complex.div_im, div_sub_div_same]
    apply div_pos _ (Complex.normSq_pos.mpr hu)
    have e : v.im * u.re - v.re * u.im = u.re * v.im - u.im * v.re := by ring
    linarith
  · intro u τ hu hτ
    refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    have e : u.re * (u * τ).im - u.im * (u * τ).re = Complex.normSq u * τ.im := by
      simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
      ring
    rw [e]
    exact mul_pos (Complex.normSq_pos.mpr hu) hτ
