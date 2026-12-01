-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An exponentially convergent trapezoidal rule on a strip

This is the Fourier-transform argument of Trefethen and Weideman,
*The Exponentially Convergent Trapezoidal Rule*, Theorem 5.1, for the
closed substrips and decay used in the Mellin certificate for 234446.a1.
Shifting the line of integration bounds the Fourier transform by an
exponential. Poisson summation and the geometric series then bound the
error in replacing the integral by a lattice sum.

https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf
-/

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology Interval

namespace LeftToSolve.BSD

private def horizontal (f : ℂ → ℂ) (y x : ℝ) : ℂ := f ((x : ℂ) + (y : ℂ) * I)

private theorem continuous_horizontal {f : ℂ → ℂ} {b y : ℝ}
    (holo : ∀ z : ℂ, |z.im| ≤ b → DifferentiableAt ℂ f z) (hy : |y| ≤ b) :
    Continuous (horizontal f y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (holo _ (by simpa using hy)).continuousAt.comp (by fun_prop)

private theorem integrable_horizontal {f : ℂ → ℂ} {D : ℝ → ℝ} {b y : ℝ}
    (holo : ∀ z : ℂ, |z.im| ≤ b → DifferentiableAt ℂ f z)
    (bound : ∀ x t : ℝ, |t| ≤ b → ‖horizontal f t x‖ ≤ D x)
    (hint : Integrable D) (hy : |y| ≤ b) :
    Integrable (horizontal f y) :=
  hint.mono' (continuous_horizontal holo hy).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ bound x y hy)

private theorem integral_horizontal_eq {f : ℂ → ℂ} {D : ℝ → ℝ} {b y : ℝ}
    (holo : ∀ z : ℂ, |z.im| ≤ b → DifferentiableAt ℂ f z)
    (bound : ∀ x t : ℝ, |t| ≤ b → ‖horizontal f t x‖ ≤ D x)
    (hint : Integrable D) (hplus : Tendsto D atTop (𝓝 0)) (hminus : Tendsto D atBot (𝓝 0))
    (hy : |y| ≤ b) :
    (∫ x : ℝ, horizontal f 0 x) = ∫ x : ℝ, horizontal f y x := by
  have hb : 0 ≤ b := (abs_nonneg y).trans hy
  let H (c T : ℝ) := ∫ x in -T..T, horizontal f c x
  let V (x : ℝ) := ∫ t in (0 : ℝ)..y, horizontal f t x
  have vNorm (x : ℝ) : ‖V x‖ ≤ D x * |y| := by
    simpa [V] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
        (f := fun t : ℝ ↦ horizontal f t x) (C := D x)
        (fun t ht ↦ bound x t ((by
          simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht) : |t| ≤ |y|).trans hy)))
  have vPlus : Tendsto V atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) vNorm (by simpa using hplus.mul_const |y|)
  have vMinus : Tendsto (fun T : ℝ ↦ V (-T)) atTop (𝓝 0) := by
    have vBot : Tendsto V atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) vNorm (by simpa using hminus.mul_const |y|)
    exact vBot.comp tendsto_neg_atTop_atBot
  have rect (T : ℝ) : H 0 T - H y T + I * V T - I * V (-T) = 0 := by
    have dOn : DifferentiableOn ℂ f
        ([[((-T : ℝ) : ℂ).re, ((T : ℂ) + (y : ℂ) * I).re]] ×ℂ
          [[((-T : ℝ) : ℂ).im, ((T : ℂ) + (y : ℂ) * I).im]]) := by
      intro z hz
      apply (holo z ?_).differentiableWithinAt
      have imMem : z.im ∈ uIcc 0 y := by simpa using hz.2
      exact (by simpa using abs_sub_left_of_mem_uIcc imMem : |z.im| ≤ |y|).trans hy
    simpa [H, V, horizontal, smul_eq_mul] using
      integral_boundary_rect_eq_zero_of_differentiableOn f ((-T : ℝ) : ℂ)
        ((T : ℂ) + (y : ℂ) * I) dOn
  have hH (c : ℝ) (hc : |c| ≤ b) :
      Tendsto (H c) atTop (𝓝 (∫ x : ℝ, horizontal f c x)) :=
    intervalIntegral_tendsto_integral (integrable_horizontal holo bound hint hc)
      tendsto_neg_atTop_atBot tendsto_id
  have limit := (((hH 0 (by simpa using hb)).sub (hH y hy)).add (vPlus.const_mul I)).sub
    (vMinus.const_mul I)
  have hzero : Tendsto (fun T : ℝ ↦ H 0 T - H y T + I * V T - I * V (-T)) atTop (𝓝 0) := by
    simpa only [rect] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) atTop (𝓝 0))
  apply sub_eq_zero.mp
  simpa using tendsto_nhds_unique limit hzero

private theorem fourier_norm_le_of_strip {f : ℂ → ℂ} {D : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (holo : ∀ z : ℂ, |z.im| ≤ b → DifferentiableAt ℂ f z)
    (bound : ∀ x y : ℝ, |y| ≤ b → ‖horizontal f y x‖ ≤ D x)
    (hint : Integrable D) (hplus : Tendsto D atTop (𝓝 0)) (hminus : Tendsto D atBot (𝓝 0))
    (t : ℝ) :
    ‖𝓕 (horizontal f 0) t‖ ≤ (∫ x : ℝ, D x) * Real.exp (-(2 * Real.pi * b) * |t|) := by
  let G (z : ℂ) := Complex.exp ((↑(-2 * Real.pi * t) * I) * z) * f z
  have hG (z : ℂ) (hz : |z.im| ≤ b) : DifferentiableAt ℂ G z :=
    ((differentiableAt_id.const_mul _).cexp).mul (holo z hz)
  have normG (y x : ℝ) :
      ‖horizontal G y x‖ = Real.exp (2 * Real.pi * t * y) * ‖horizontal f y x‖ := by
    unfold horizontal G
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  let A := Real.exp (2 * Real.pi * |t| * b)
  have Abound (x y : ℝ) (hy : |y| ≤ b) : ‖horizontal G y x‖ ≤ A * D x := by
    rw [normG]
    have hty : t * y ≤ |t| * b := by
      calc
        t * y ≤ |t * y| := le_abs_self _
        _ = |t| * |y| := abs_mul _ _
        _ ≤ |t| * b := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    have expLe : Real.exp (2 * Real.pi * t * y) ≤ A := by
      apply Real.exp_le_exp.mpr
      simpa only [A, mul_assoc] using mul_le_mul_of_nonneg_left hty (by positivity : 0 ≤ 2 * Real.pi)
    exact mul_le_mul expLe (bound x y hy) (norm_nonneg _)
      (Real.exp_pos _).le
  let y := if 0 ≤ t then -b else b
  have hy : |y| ≤ b := by
    dsimp [y]
    split <;> simp [abs_of_nonneg hb]
  have expy : 2 * Real.pi * t * y = -(2 * Real.pi * b) * |t| := by
    dsimp [y]
    split
    · rename_i ht
      rw [abs_of_nonneg ht]
      ring
    · rename_i ht
      rw [abs_of_neg (lt_of_not_ge ht)]
      ring
  have integralShift := integral_horizontal_eq hG Abound (hint.const_mul A)
    (by simpa using hplus.const_mul A) (by simpa using hminus.const_mul A) hy
  have FourierEq : 𝓕 (horizontal f 0) t = ∫ x : ℝ, horizontal G 0 x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1 with x : 1
    simp only [G, horizontal, ofReal_zero, zero_mul, add_zero, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [FourierEq, integralShift, mul_comm]
  calc
    ‖∫ x : ℝ, horizontal G y x‖ ≤ ∫ x : ℝ, Real.exp (-(2 * Real.pi * b) * |t|) * D x := by
      apply norm_integral_le_of_norm_le (hint.const_mul _)
      exact Eventually.of_forall fun x ↦ by
        rw [normG, expy]
        exact mul_le_mul_of_nonneg_left (bound x y hy) (Real.exp_pos _).le
    _ = _ := integral_const_mul _ _

private theorem lattice_sum_error {F : ℤ → ℂ} {M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hF : ∀ n : ℤ, ‖F n‖ ≤ M * q ^ n.natAbs) :
    Summable F ∧ ‖(∑' n : ℤ, F n) - F 0‖ ≤ 2 * M * q / (1 - q) := by
  have geom := summable_geometric_of_lt_one hq0 hq1
  have posBound (n : ℕ) : ‖F n‖ ≤ M * q ^ n := by simpa using hF n
  have negBound (n : ℕ) : ‖F (-(n + 1))‖ ≤ M * q ^ (n + 1) := by
    simpa only [Int.natAbs_neg, ← Nat.cast_succ, Int.natAbs_natCast] using hF (-(n + 1))
  have posSummable : Summable (fun n : ℕ ↦ F n) := (geom.mul_left M).of_norm_bounded posBound
  have negSummable : Summable (fun n : ℕ ↦ F (-(n + 1))) :=
    ((summable_nat_add_iff 1).mpr (geom.mul_left M)).of_norm_bounded negBound
  refine ⟨Summable.of_nat_of_neg_add_one posSummable negSummable, ?_⟩
  have tailBound (a : ℕ → ℂ) (bound : ∀ n, ‖a n‖ ≤ M * q ^ (n + 1)) :
      ‖∑' n, a n‖ ≤ M * q / (1 - q) := by
    have gm := geom.mul_left (M * q)
    have bound' (n : ℕ) : ‖a n‖ ≤ M * q * q ^ n := by
      simpa only [pow_succ', ← mul_assoc] using bound n
    have absSum : Summable (fun n ↦ ‖a n‖) :=
      gm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) bound'
    refine (norm_tsum_le_tsum_norm absSum).trans ((absSum.tsum_le_tsum bound' gm).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  rw [tsum_of_nat_of_neg_add_one posSummable negSummable, posSummable.tsum_eq_zero_add, Nat.cast_zero, add_assoc,
    add_sub_cancel_left]
  refine (norm_add_le _ _).trans ((add_le_add (tailBound (fun n : ℕ ↦ F (n + 1)) ?_)
    (tailBound _ negBound)).trans_eq ?_)
  · intro n
    simpa only [Nat.cast_add, Nat.cast_one] using posBound (n + 1)
  · ring

/-- The error bound for the unit-spaced infinite trapezoidal rule.

The integrable envelope is uniform on the closed substrip, and the polynomial
decay on the real axis permits the use of Poisson summation. -/
theorem unit_trapezoidal_error_le_of_strip {f : ℂ → ℂ} {D : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (holo : ∀ z : ℂ, |z.im| ≤ b → DifferentiableAt ℂ f z)
    (bound : ∀ x y : ℝ, |y| ≤ b → ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ D x)
    (hint : Integrable D) (hplus : Tendsto D atTop (𝓝 0)) (hminus : Tendsto D atBot (𝓝 0))
    (hdecay : Asymptotics.IsBigO (cocompact ℝ) (fun x : ℝ ↦ f x)
      (fun x : ℝ ↦ |x| ^ (-(2 : ℝ)))) :
    ‖(∑' n : ℤ, f n) - (∫ x : ℝ, f x)‖ ≤
      2 * (∫ x : ℝ, D x) / (Real.exp (2 * Real.pi * b) - 1) := by
  let g : ℝ → ℂ := horizontal f 0
  let F (n : ℤ) := 𝓕 g (n : ℝ)
  let a := 2 * Real.pi * b
  let q := Real.exp (-a)
  have ha : 0 < a := by dsimp [a]; positivity
  have hq1 : q < 1 := by exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have Fbound (n : ℤ) : ‖F n‖ ≤ (∫ x : ℝ, D x) * q ^ n.natAbs := by
    have hcast : (n.natAbs : ℝ) = |(n : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun m : ℤ ↦ (m : ℝ)) (Int.natCast_natAbs n)
    have expo : q ^ n.natAbs = Real.exp (-a * |(n : ℝ)|) := by
      rw [show q = Real.exp (-a) from rfl, ← Real.exp_nat_mul, hcast, mul_comm]
    rw [expo]
    exact fourier_norm_le_of_strip hb.le holo bound hint hplus hminus n
  obtain ⟨sumF, error⟩ := lattice_sum_error (Real.exp_pos _).le hq1 Fbound
  have continuous_g : Continuous g := continuous_horizontal holo (by simpa using hb.le)
  have gDecay : Asymptotics.IsBigO (cocompact ℝ) g (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
    have gEq : g = (fun x : ℝ ↦ f x) := funext fun x ↦ by simp [g, horizontal]
    rwa [gEq]
  have poisson : (∑' n : ℤ, f n) = ∑' n : ℤ, F n := by
    simpa [F, g, horizontal] using
      Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable continuous_g one_lt_two gDecay sumF 0
  have zeroFourier : F 0 = ∫ x : ℝ, f x := by
    simp [F, g, horizontal, Real.fourier_real_eq_integral_exp_smul]
  rw [poisson, ← zeroFourier]
  refine error.trans_eq ?_
  change 2 * (∫ x : ℝ, D x) * Real.exp (-a) / (1 - Real.exp (-a)) =
    2 * (∫ x : ℝ, D x) / (Real.exp a - 1)
  have den : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  rw [Real.exp_neg]
  field_simp

private theorem integral_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) {h : ℝ} (hh : 0 < h) :
    (∫ x : ℝ, h • F (h * x)) = ∫ x : ℝ, F x := by
  rw [integral_smul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hh), smul_smul,
    mul_inv_cancel₀ hh.ne', one_smul]

/-- The exponentially convergent trapezoidal rule for mesh width `h`. -/
theorem trapezoidal_error_le_of_strip {f : ℂ → ℂ} {D : ℝ → ℝ} {b h : ℝ} (hb : 0 < b) (hh : 0 < h)
    (holo : ∀ z : ℂ, |z.im| ≤ b → DifferentiableAt ℂ f z)
    (bound : ∀ x y : ℝ, |y| ≤ b → ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ D x)
    (hint : Integrable D) (hplus : Tendsto D atTop (𝓝 0)) (hminus : Tendsto D atBot (𝓝 0))
    (hdecay : Asymptotics.IsBigO (cocompact ℝ) (fun x : ℝ ↦ f x)
      (fun x : ℝ ↦ |x| ^ (-(2 : ℝ)))) :
    ‖(h : ℂ) * (∑' n : ℤ, f ((h : ℂ) * n)) - (∫ x : ℝ, f x)‖ ≤
      2 * (∫ x : ℝ, D x) / (Real.exp (2 * Real.pi * b / h) - 1) := by
  let g (z : ℂ) := (h : ℂ) * f ((h : ℂ) * z)
  let D' (x : ℝ) := h * D (h * x)
  have hG (z : ℂ) (hz : |z.im| ≤ b / h) : DifferentiableAt ℂ g z := by
    have him : |((h : ℂ) * z).im| ≤ b := by
      simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos hh]
      have := (le_div_iff₀ hh).mp hz
      simpa [mul_comm] using this
    exact ((holo _ him).comp z (differentiableAt_id.const_mul _)).const_mul _
  have gBound (x y : ℝ) (hy : |y| ≤ b / h) :
      ‖g ((x : ℂ) + (y : ℂ) * I)‖ ≤ D' x := by
    have hy' : |h * y| ≤ b := by
      rw [abs_mul, abs_of_pos hh, mul_comm]
      exact (le_div_iff₀ hh).mp hy
    have pointEq : (h : ℂ) * ((x : ℂ) + (y : ℂ) * I) =
        ((h * x : ℝ) : ℂ) + ((h * y : ℝ) : ℂ) * I := by push_cast; ring
    simp only [g, D', norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hh, pointEq]
    exact mul_le_mul_of_nonneg_left (bound (h * x) (h * y) hy') hh.le
  have scalePlus : Tendsto (fun x : ℝ ↦ h * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hh).mpr tendsto_id
  have scaleMinus : Tendsto (fun x : ℝ ↦ h * x) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos hh).mpr tendsto_id
  have scaleCocompact : Tendsto (fun x : ℝ ↦ h * x) (cocompact ℝ) (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨scaleMinus.mono_right le_sup_left, scalePlus.mono_right le_sup_right⟩
  have gDecay : Asymptotics.IsBigO (cocompact ℝ) (fun x : ℝ ↦ g x)
      (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) := by
    have scaled := (hdecay.comp_tendsto scaleCocompact).const_mul_left (h : ℂ)
    have scaled' : Asymptotics.IsBigO (cocompact ℝ) (fun x : ℝ ↦ g x)
        (fun x : ℝ ↦ h ^ (-(2 : ℝ)) * |x| ^ (-(2 : ℝ))) := by
      simpa only [Function.comp_def, g, Complex.ofReal_mul, abs_mul, abs_of_pos hh,
        Real.mul_rpow hh.le (abs_nonneg _)] using scaled
    exact scaled'.trans ((Asymptotics.isBigO_refl _ _).const_mul_left _)
  have ig : (∫ x : ℝ, g x) = ∫ x : ℝ, f x := by
    simpa [g, Complex.real_smul, Complex.ofReal_mul] using integral_scaled (fun x : ℝ ↦ f x) hh
  have iD : (∫ x : ℝ, D' x) = ∫ x : ℝ, D x := by
    simpa [D', smul_eq_mul] using integral_scaled D hh
  have sumg : (∑' n : ℤ, g n) = (h : ℂ) * (∑' n : ℤ, f ((h : ℂ) * n)) := by
    simp only [g, tsum_mul_left]
  have error := unit_trapezoidal_error_le_of_strip (div_pos hb hh) hG gBound
    ((hint.comp_mul_left' hh.ne').const_mul h)
    (by simpa [D'] using (hplus.comp scalePlus).const_mul h)
    (by simpa [D'] using (hminus.comp scaleMinus).const_mul h)
    gDecay
  simpa only [sumg, ig, iD, ← mul_div_assoc] using error

private theorem exp_grid_lower_bound : (10 : ℝ) ^ 218 < Real.exp (160 * Real.pi) := by
  have exp_small : 10 < Real.exp (2303 / 1000) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (2303 / 1000 : ℝ)) 23)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  calc
    (10 : ℝ) ^ 218 < (Real.exp (2303 / 1000)) ^ 218 :=
      pow_lt_pow_left₀ exp_small (by norm_num) (by decide)
    _ = Real.exp (218 * (2303 / 1000)) := by
      simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (2303 / 1000) 218).symm
    _ < Real.exp (160 * Real.pi) := Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_d2])

/-- The discretization bound used by the second-moment certificate for 234446.a1. -/
theorem mellin_grid_error_le {f : ℂ → ℂ} {D : ℝ → ℝ}
    (holo : ∀ z : ℂ, |z.im| ≤ 1 → DifferentiableAt ℂ f z)
    (bound : ∀ x y : ℝ, |y| ≤ 1 → ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ D x)
    (hint : Integrable D) (hplus : Tendsto D atTop (𝓝 0)) (hminus : Tendsto D atBot (𝓝 0))
    (hdecay : Asymptotics.IsBigO (cocompact ℝ) (fun x : ℝ ↦ f x)
      (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))))
    (mass : (∫ x : ℝ, D x) ≤ 16 * 161 ^ 2 * 160 ^ 3) :
    ‖(1 / 80 : ℂ) * (∑' n : ℤ, f ((1 / 80 : ℂ) * n)) - (∫ x : ℝ, f x)‖ ≤
      2 * (16 * 161 ^ 2 * 160 ^ 3) / ((10 : ℝ) ^ 218 - 1) := by
  have error := trapezoidal_error_le_of_strip (b := 1) (h := 1 / 80)
    (by norm_num) (by norm_num) holo bound hint hplus hminus hdecay
  rw [show 2 * Real.pi * 1 / (1 / 80) = 160 * Real.pi by ring] at error
  push_cast at error
  refine error.trans ?_
  have hden : 0 < (10 : ℝ) ^ 218 - 1 := by positivity
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (16 * 161 ^ 2 * 160 ^ 3 : ℝ))
    hden (sub_le_sub_right exp_grid_lower_bound.le 1)).trans'
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mass (by norm_num))
        (hden.trans_le (sub_le_sub_right exp_grid_lower_bound.le 1)).le)

end LeftToSolve.BSD
