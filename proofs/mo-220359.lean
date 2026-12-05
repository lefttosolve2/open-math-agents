import OMAStatements.S_mo_220359
import Mathlib

private lemma area_mul (u t : ℂ) :
    u.re * (u*t).im - u.im * (u*t).re = Complex.normSq u * t.im := by
  rw [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  constructor
  · intro u v h
    have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    have he : u * (v/u) = v := by field_simp
    refine ⟨hu, ?_, he⟩
    have ha := area_mul u (v/u)
    rw [he] at ha
    rw [← he]
    simp_all
  · intro u t hu ht
    rw [area_mul]
    exact ⟨mul_pos (Complex.normSq_pos.mpr hu) ht, by field_simp⟩
