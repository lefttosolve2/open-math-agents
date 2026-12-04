import OMAStatements.S_arxiv_2611_25844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have hx2 : 0 < 1 - x ^ 2 := by
    obtain ⟨h1, h2⟩ := hx
    nlinarith
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx2
  set s := Real.sqrt (1 - x ^ 2) with hsdef
  have hr : OMA.S_arxiv_2611_25844.radius x = 1 / s := rfl
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hfun : (fun ξ : ℝ => Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I)) =
      fun ξ : ℝ => Complex.exp (((z : ℂ) * Complex.I) * (ξ : ℂ)) := by
    funext ξ
    push_cast
    ring_nf
  rw [hfun, hr]
  by_cases hz : z = 0
  · subst hz
    simp
    field_simp
    norm_num
  · have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz
    rw [integral_exp_mul_complex (mul_ne_zero hzC Complex.I_ne_zero)]
    rw [Real.sinc_of_ne_zero (div_ne_zero hz hs.ne')]
    push_cast
    simp only [Complex.sin]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
