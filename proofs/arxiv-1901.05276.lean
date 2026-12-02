import OMAStatements.S_arxiv_1901_05276
import Mathlib

/-!
With `w = e^{-z} / z` we have `‖w‖ ≤ e^{-Re z} / 2 ≤ 1`, so `‖e^w - 1‖ ≤ 2 ‖w‖` and
`Re (z e^w) ≥ Re z - ‖z‖ ‖e^w - 1‖ ≥ Re z - 2 e^{-Re z}`. For `x = Re z ≥ 2`,
`e^x ≥ 1 + x + x²/2` gives `2 e^{-x} ≤ 0.3 x`, so `Re (z e^w) ≥ 0.7 Re z`; multiply by `λ ≥ 2`.
-/

open OMA.S_arxiv_1901_05276

namespace OMA.P_arxiv_1901_05276

theorem final : ∀ (lam : ℝ) (z : ℂ), 2 ≤ lam → 2 ≤ z.re →
    0.7 * lam * z.re ≤ (f lam z).re := by
  intro lam z hlam hz
  set x := z.re with hx
  have hzn : x ≤ ‖z‖ := Complex.re_le_norm z
  have hz0 : z ≠ 0 := by intro h; rw [h] at hx; simp at hx; linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set w := Complex.exp (-z) / z with hw
  have hexp : ‖Complex.exp (-z)‖ = Real.exp (-x) := by
    rw [Complex.norm_exp]; simp [hx]
  have hwn : ‖w‖ = Real.exp (-x) / ‖z‖ := by rw [hw, norm_div, hexp]
  have hex1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwn, div_le_one hzpos]; linarith
  have hbound : ‖z * (Complex.exp w - 1)‖ ≤ 2 * Real.exp (-x) := by
    rw [norm_mul]
    calc ‖z‖ * ‖Complex.exp w - 1‖ ≤ ‖z‖ * (2 * ‖w‖) :=
          mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hw1) (norm_nonneg _)
      _ = 2 * Real.exp (-x) := by rw [hwn]; field_simp
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x by linarith)
  have hexpx : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hsmall : 2 * Real.exp (-x) ≤ 0.3 * x := by
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have h3 : 2 ≤ 0.3 * x * Real.exp x := by
      have : 0.3 * x * (1 + x + x ^ 2 / 2) ≥ 3 := by nlinarith
      nlinarith
    nlinarith [Real.exp_pos (-x)]
  have hre : (z * Complex.exp w).re ≥ 0.7 * x := by
    have e1 : z * Complex.exp w = z + z * (Complex.exp w - 1) := by ring
    rw [e1, Complex.add_re]
    have := (abs_le.1 (Complex.abs_re_le_norm (z * (Complex.exp w - 1)))).1
    rw [← hx]
    linarith
  have hfre : (f lam z).re = lam * (z * Complex.exp w).re := by
    simp only [f, hw, mul_assoc, Complex.re_ofReal_mul]
  rw [hfre]
  nlinarith

end OMA.P_arxiv_1901_05276

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_05276.main :=
  OMA.P_arxiv_1901_05276.final
