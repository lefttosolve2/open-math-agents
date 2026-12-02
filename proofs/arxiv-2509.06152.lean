import OMAStatements.S_arxiv_2509_06152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152.main := by
  refine ⟨fun s => ?_, ?_⟩
  · have h := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show s / 2 + 1 / 2 = (s + 1) / 2 by ring, show 2 * (s / 2) = s by ring,
      show (1 : ℂ) - s = 1 + -s by ring] at h
    rw [mul_assoc, h]
    have h2 : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      have := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-s)
      simpa using this
    have h3 : (2 : ℂ) ^ (1 + -s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    rw [h2, h3]
    ring
  · have h := Real.Gamma_mul_Gamma_one_sub (2 / 3)
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at h
    rw [h]
    have hs : Real.sin (Real.pi * (2 / 3)) = Real.sqrt 3 / 2 := by
      rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [hs]
    have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    field_simp
