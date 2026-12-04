import OMAStatements.S_arxiv_2205_14416
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw hzw
  set ξ : ℂ := (q : ℂ) + z with hξ
  set η : ℂ := (q : ℂ) + w with hη
  have hξre : ξ.re = q + z.re := by simp [hξ]
  have hηre : η.re = q + w.re := by simp [hη]
  have hξpos : 0 < ξ.re := by rw [hξre]; linarith
  have hηpos : 0 < η.re := by rw [hηre]; linarith
  have hξn : q ≤ ‖ξ‖ := le_trans (by rw [hξre]; linarith) (Complex.re_le_norm ξ)
  have hn1 : ‖η‖ ≤ 2 * ‖ξ‖ := by
    have e : η = ξ + (w - z) := by rw [hξ, hη]; ring
    calc ‖η‖ = ‖ξ + (w - z)‖ := by rw [e]
      _ ≤ ‖ξ‖ + ‖w - z‖ := norm_add_le _ _
      _ = ‖ξ‖ + ‖z - w‖ := by rw [norm_sub_rev]
      _ ≤ 2 * ‖ξ‖ := by linarith
  have hre : ξ.re ≤ 2 * η.re := by
    have h1 : (z - w).re ≤ ‖z - w‖ := Complex.re_le_norm _
    rw [Complex.sub_re] at h1
    rw [hξre, hηre]; linarith
  have hξ0 : 0 < ‖ξ‖ := lt_of_lt_of_le hξpos (Complex.re_le_norm ξ)
  have hη0 : 0 < ‖η‖ := lt_of_lt_of_le hηpos (Complex.re_le_norm η)
  rw [one_div, one_div, Complex.inv_re, Complex.inv_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : ‖η‖ ^ 2 ≤ 4 * ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg η]
  nlinarith [mul_le_mul_of_nonneg_left h4 hξpos.le, mul_le_mul_of_nonneg_right hre (sq_nonneg ‖ξ‖)]
