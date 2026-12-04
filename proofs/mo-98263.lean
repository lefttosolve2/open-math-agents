import OMAStatements.S_mo_98263
import Mathlib

namespace FbAux
open scoped FourierTransform

theorem fbound (g : ℝ → ℂ) (w : ℝ) : ‖𝓕 g w‖ ≤ ∫ x : ℝ, ‖g x‖ := by
  rw [Real.fourier_real_eq]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext v
  rw [Circle.norm_smul]

end FbAux

open MeasureTheory in
open scoped FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_98263.main := by
  intro f hf hd hdi hxf R δ M S hR hnet hM y
  set C := 2 * Real.pi * ∫ x : ℝ, ‖x • f x‖ with hC
  by_cases hy : |y| ≤ R
  · obtain ⟨s, hs, hys⟩ := hnet y hy
    have hderiv : ∀ x : ℝ, HasDerivAt (𝓕 f)
        (𝓕 (fun v : ℝ => (-2 * Real.pi * Complex.I * v) • f v) x) x :=
      fun x => Real.hasDerivAt_fourier hf hxf x
    have hbound : ∀ x : ℝ, ‖deriv (𝓕 f) x‖ ≤ C := by
      intro x
      rw [(hderiv x).deriv]
      refine (FbAux.fbound _ x).trans (le_of_eq ?_)
      rw [hC, ← integral_const_mul]
      congr 1
      funext v
      rw [norm_smul, norm_smul]
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      ring
    have hmv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := 𝓕 f) (fun x _ => (hderiv x).differentiableAt) (fun x _ => hbound x)
      (Set.mem_univ s) (Set.mem_univ y)
    have hC0 : 0 ≤ C := by rw [hC]; positivity
    have h1 : ‖𝓕 f y‖ ≤ M + C * δ := by
      have e : 𝓕 f y = 𝓕 f s + (𝓕 f y - 𝓕 f s) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h2 := hM s hs
      have h3 : ‖y - s‖ ≤ δ := by rw [Real.norm_eq_abs]; exact hys
      have h4 : C * ‖y - s‖ ≤ C * δ := mul_le_mul_of_nonneg_left h3 hC0
      linarith
    exact h1.trans (le_max_left _ _)
  · push Not at hy
    have hy0 : 0 < |y| := lt_trans hR hy
    have hfd := congrFun (Real.fourier_deriv hf hd hdi) y
    have hn : ‖𝓕 (deriv f) y‖ = 2 * Real.pi * |y| * ‖𝓕 f y‖ := by
      rw [hfd, norm_smul]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    have hb := FbAux.fbound (deriv f) y
    rw [hn] at hb
    have hpos : 0 < 2 * Real.pi * R := by positivity
    have hle : ‖𝓕 f y‖ ≤ (∫ x : ℝ, ‖deriv f x‖) / (2 * Real.pi * R) := by
      rw [le_div_iff₀ hpos]
      have h5 : 2 * Real.pi * R * ‖𝓕 f y‖ ≤ 2 * Real.pi * |y| * ‖𝓕 f y‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have := Real.pi_pos
        nlinarith
      linarith
    exact hle.trans (le_max_right _ _)
