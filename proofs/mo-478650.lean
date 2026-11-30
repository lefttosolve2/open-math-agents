import OMAStatements.S_mo_478650
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

-- Problem: is exp(-x²/2) an eigenfunction of T f(x) = ∫₀^∞ e^{-(x+y)²/2} f(y) dy?
-- (MathOverflow 478650)
-- Disproof: the identity would give g(x) = ∫₀^∞ e^{-xy-y²} dy = λ for all x ≥ 0. But
-- g(0) = √π/2 (Gaussian integral) while g(4) ≤ ∫₀^∞ e^{-4y} dy = 1/4.

open MeasureTheory Set Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, h⟩
  have key : ∀ x : ℝ, 0 ≤ x → ∫ y in Ioi (0 : ℝ), exp (-x * y - y ^ 2) = μ := by
    intro x hx
    have hx' := h x hx
    have e : (fun y : ℝ => exp (-(x + y) ^ 2 / 2) * exp (-y ^ 2 / 2)) =
        fun y => exp (-x ^ 2 / 2) * exp (-x * y - y ^ 2) := by
      funext y
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    rw [e, integral_const_mul, mul_comm μ] at hx'
    exact mul_left_cancel₀ (exp_pos _).ne' hx'
  have g0 : ∫ y in Ioi (0 : ℝ), exp (-0 * y - y ^ 2) = √π / 2 := by
    have e : (fun y : ℝ => exp (-0 * y - y ^ 2)) = fun y => exp (-1 * y ^ 2) := by
      funext y
      congr 1
      ring
    rw [e, integral_gaussian_Ioi, div_one]
  have g4 : ∫ y in Ioi (0 : ℝ), exp (-4 * y - y ^ 2) ≤ 1 / 4 := by
    have hg : IntegrableOn (fun y : ℝ => exp (-4 * y)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have hf : IntegrableOn (fun y : ℝ => exp (-4 * y - y ^ 2)) (Ioi 0) := by
      refine Integrable.mono' hg ?_ ?_
      · exact (by fun_prop : Continuous fun y : ℝ => exp (-4 * y - y ^ 2)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.2 (by nlinarith [sq_nonneg y])
    calc ∫ y in Ioi (0 : ℝ), exp (-4 * y - y ^ 2) ≤ ∫ y in Ioi (0 : ℝ), exp (-4 * y) :=
          setIntegral_mono hf hg fun y => exp_le_exp.2 (by nlinarith [sq_nonneg y])
      _ = 1 / 4 := by
        rw [integral_exp_mul_Ioi (by norm_num) 0]
        norm_num
  have h0 := key 0 le_rfl
  have h4 := key 4 (by norm_num)
  rw [g0] at h0
  rw [h4, ← h0] at g4
  have hpi : (1 : ℝ) < √π := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.two_le_pi]
  linarith
