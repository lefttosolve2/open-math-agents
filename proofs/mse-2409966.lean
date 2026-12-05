import OMAStatements.S_mse_2409966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2409966.main := by
  intro z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have e : 1 / z - 1 / 2 = (2 - z) / (2 * z) := by
    first | (field_simp; ring) | field_simp
  rw [e, norm_div, norm_mul]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h2 : ‖(2 : ℂ)‖ = 2 := by first | norm_num | simp
  rw [h2, div_lt_iff₀ (by positivity)]
  have k : ‖2 - z‖ ^ 2 < ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    first
    | (simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]; nlinarith)
    | (simp; nlinarith)
    | (norm_num; nlinarith)
  have k2 : ‖2 - z‖ < ‖z‖ := by nlinarith [norm_nonneg (2 - z), norm_nonneg z]
  linarith
