import OMAStatements.S_arxiv_2510_23430
import Mathlib

open OMA.S_arxiv_2510_23430

namespace OMA.P_arxiv_2510_23430

/-! The series is K · ∑ w^m with w = y z / (1+y) (so ‖w‖ ≤ y/(1+y) < 1) and K = (y−x) z / (1+y)²;
summing the geometric series and clearing denominators gives the left-hand side. -/

end OMA.P_arxiv_2510_23430

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := by
  intro p x y _ _ _ _ hy hxy
  have hy1 : (0 : ℝ) < 1 + y := by linarith
  refine ⟨fun z hz => ?_, fun m => ?_⟩
  · set w : ℂ := ((y / (1 + y) : ℝ) : ℂ) * z with hw
    have hq0 : 0 ≤ y / (1 + y) := div_nonneg hy hy1.le
    have hq1 : y / (1 + y) < 1 := (div_lt_one hy1).2 (by linarith)
    have hwn : ‖w‖ < 1 := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0]
      calc y / (1 + y) * ‖z‖ ≤ y / (1 + y) * 1 := by gcongr
        _ < 1 := by linarith
    have hgeom := (hasSum_geometric_of_norm_lt_one hwn).mul_left
      (((y - x) / (1 + y) ^ 2 : ℝ) * z)
    have hy1c : (1 + (y : ℂ)) ≠ 0 := by
      have : ((1 + y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
      simpa using this
    have hw1 : (1 : ℂ) - w ≠ 0 := by
      intro h
      have h1 : w = 1 := (sub_eq_zero.mp h).symm
      rw [h1, norm_one] at hwn
      linarith
    have hden : (1 : ℂ) - y * (z - 1) ≠ 0 := by
      have e : (1 : ℂ) - y * (z - 1) = (1 + y) * (1 - w) := by
        rw [hw]; push_cast; field_simp; ring
      rw [e]; exact mul_ne_zero hy1c hw1
    have hfun : (fun m : ℕ => (coeff x y m : ℂ) * z ^ (m + 1))
        = fun i => (((y - x) / (1 + y) ^ 2 : ℝ) : ℂ) * z * w ^ i := by
      funext m
      rw [hw]; unfold coeff; push_cast
      simp only [div_pow, mul_pow]
      have hp : (1 + (y : ℂ)) ^ m ≠ 0 := pow_ne_zero _ hy1c
      field_simp
      ring
    have hval : (1 - x * (z - 1)) / (1 - y * (z - 1)) - (1 + x) / (1 + y)
        = (((y - x) / (1 + y) ^ 2 : ℝ) : ℂ) * z * (1 - w)⁻¹ := by
      have e : (1 : ℂ) - y * (z - 1) = (1 + y) * (1 - w) := by
        rw [hw]; push_cast; field_simp; ring
      rw [div_sub_div _ _ hden hy1c, div_eq_iff (mul_ne_zero hden hy1c), e,
        show (((y - x) / (1 + y) ^ 2 : ℝ) : ℂ) * z * (1 - w)⁻¹ * ((1 + y) * (1 - w) * (1 + y))
          = (((y - x) / (1 + y) ^ 2 : ℝ) : ℂ) * z * (1 + y) * (1 + y) * ((1 - w)⁻¹ * (1 - w)) by ring,
        inv_mul_cancel₀ hw1, mul_one, hw]
      push_cast
      field_simp
      ring
    rw [hfun, hval]
    exact hgeom
  · unfold coeff
    have : 0 ≤ y - x := by linarith
    positivity
