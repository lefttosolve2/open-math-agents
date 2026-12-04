import OMAStatements.S_mo_125500
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_125500 MeasureTheory Real Set

theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  let K (x : ℝ) := exp (-(2 : ℝ) * x^2)
  let U (x : ℝ) := x * K x
  let W (c x : ℝ) := x * K (x-c)
  let A := 4 * √2 / (l * √π)
  have hK : Integrable K := integrable_exp_neg_mul_sq (by norm_num)
  have hU : Integrable U := integrable_mul_exp_neg_mul_sq (by norm_num)
  have hU0 : ∫ x, U x = 0 := by
    have h := integral_neg_eq_self U volume
    have he : (fun x => U (-x)) = fun x => -U x := by
      funext x
      simp [U,K,neg_sq]
    rw [he, integral_neg] at h
    linarith
  have hW (c : ℝ) : W c = (fun x => U x + c * K x) ∘ (fun x => x + -c) := by
    funext x
    simp only [W, Function.comp_apply, sub_eq_add_neg, U]
    ring
  have hWi (c : ℝ) : Integrable (W c) := by
    rw [hW]
    exact (measurePreserving_add_right volume (-c)).integrable_comp_of_integrable
      (hU.add (hK.const_mul c))
  have hWI (c : ℝ) : (∫ x, W c x) = c * √(π/2) := by
    rw [hW]
    change (∫ x : ℝ, (fun y : ℝ => U y + c * K y) (x + -c)) = _
    calc
      _ = ∫ x : ℝ, U x + c * K x :=
        integral_add_right_eq_self (μ := volume) (fun x : ℝ => U x + c * K x) (-c)
      _ = _ := by
        rw [integral_add hU (hK.const_mul c), hU0, zero_add, integral_const_mul]
        exact congrArg (c * ·) (integral_gaussian 2)
  have hF : f l = fun x => A/2 * (W (l/2) x - W (-l/2) x) := by
    funext x
    have he₁ : K (x-l/2) = exp (-(1/2) * l^2) * exp (2*l*x) * K x := by
      dsimp [K]
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    have he₂ : K (x-(-l/2)) = exp (-(1/2) * l^2) * exp (-(2*l*x)) * K x := by
      dsimp [K]
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    rw [f, Real.sinh_eq, show -2 * x^2 = -(2:ℝ) * x^2 from rfl]
    dsimp only [W]
    rw [he₁, he₂]
    change A * exp (-(1/2) * l^2) * ((exp (2*l*x) - exp (-(2*l*x)))/2) * x * K x = _
    ring
  have hFi : Integrable (f l) := by
    rw [hF]
    exact ((hWi (l/2)).sub (hWi (-l/2))).const_mul (A/2)
  have hFe : ∀ x, f l (-x) = f l x := by
    intro x
    unfold f
    rw [show 2*l*(-x) = -(2*l*x) by ring, sinh_neg, neg_sq]
    ring
  refine ⟨fun x hx => ?_, hFi.integrableOn, ?_⟩
  · unfold f
    positivity
  · have hwhole : ∫ x, f l x = 2 := by
      rw [hF, integral_const_mul, integral_sub (hWi _) (hWi _), hWI, hWI,
        sqrt_div pi_nonneg]
      have hπ : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have h₂ : √(2 : ℝ) ≠ 0 := by positivity
      dsimp [A]
      field_simp [hl.ne',hπ,h₂]
      ring
    have hhalf : ∫ x in Iic (0:ℝ), f l x = ∫ x in Ioi (0:ℝ), f l x := by
      simpa only [neg_zero, hFe] using (integral_comp_neg_Ioi 0 (f l)).symm
    rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hFi, compl_Ioi, hhalf] at hwhole
    linarith
