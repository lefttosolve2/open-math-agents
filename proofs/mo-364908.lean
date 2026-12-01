import OMAStatements.S_mo_364908
import Mathlib

/-!
Write `w(s) = 1 / √s` for `s > 0` and `w(s) = 0` for `s ≤ 0`.
The Abel transform `Aₙ(u) = ∫ fₙ(t) w(t - u) dt` of the signed Laguerre
density on the positive half-line is a nonnegative multiple of a Hermite
square for `u ≥ 0`. For `c > 0`, the value `Aₙ(-c)` is
`(√c / π) ∫₀^∞ Aₙ(x) / (√x (c + x)) dx`.

The identity `∫ w(x) w(r - x) dx = π 1_{r > 0}` expresses the exterior
half-plane integral as
`(√a₁ √a₂ / π) ∫ Aₙ(a₁ x) Aₘ(a₂ (1 - x)) dx`.
-/

open MeasureTheory Polynomial Set Filter
open scoped Topology
open OMA.S_mo_364908

namespace OMA

noncomputable section

private def laguerreStep (p : ℝ[X]) : ℝ[X] := p - derivative p

-- This polynomial is (-1)ⁿ n! times the classical Laguerre polynomial.
private def signedLaguerre (n : ℕ) : ℝ[X] := laguerreStep^[n] (X ^ n)

private lemma iterate_laguerreStep_C_mul (n : ℕ) (c : ℝ) (p : ℝ[X]) :
    laguerreStep^[n] (C c * p) = C c * laguerreStep^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [laguerreStep, mul_sub]

private lemma laguerre_of_signed (n : ℕ) :
    C (1 / (n.factorial : ℝ)) * signedLaguerre n = (-1 : ℝ[X]) ^ n * laguerre n := by
  have h (k : ℕ) (p : ℝ[X]) :
      laguerreStep^[k] p = (-1 : ℝ[X]) ^ k * (fun q : ℝ[X] => derivative q - q)^[k] p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [laguerreStep, derivative_mul, derivative_pow, derivative_neg, derivative_one,
        neg_zero, mul_zero, zero_mul, zero_add, pow_succ]
      ring
  rw [laguerre, signedLaguerre, ← iterate_laguerreStep_C_mul, h]

private lemma derivative_iterate_laguerreStep (n : ℕ) (p : ℝ[X]) :
    derivative (laguerreStep^[n] p) = laguerreStep^[n] (derivative p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', laguerreStep, derivative_sub, ih]

private lemma laguerreStep_sub (p q : ℝ[X]) :
    laguerreStep (p - q) = laguerreStep p - laguerreStep q := by
  simp only [laguerreStep, derivative_sub]
  ring

private lemma laguerreStep_C_mul (c : ℝ) (p : ℝ[X]) :
    laguerreStep (C c * p) = C c * laguerreStep p :=
  iterate_laguerreStep_C_mul 1 c p

private lemma laguerreStep_X_mul (p : ℝ[X]) :
    laguerreStep (X * p) = X * laguerreStep p - p := by
  simp only [laguerreStep, derivative_mul, derivative_X, one_mul]
  ring

private lemma iterate_laguerreStep_X_mul (n : ℕ) (p : ℝ[X]) :
    laguerreStep^[n + 1] (X * p) = X * laguerreStep^[n + 1] p - C (n + 1 : ℝ) * laguerreStep^[n] p := by
  induction n with
  | zero => simp [laguerreStep, derivative_mul]; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [Function.iterate_succ_apply' (n := n + 1), Function.iterate_succ_apply' (n := n)]
    rw [laguerreStep_sub, laguerreStep_X_mul, laguerreStep_C_mul]
    simp only [← Function.iterate_succ_apply', Nat.cast_succ, map_add, map_one]
    ring

private lemma signedLaguerre_zero : signedLaguerre 0 = 1 := by simp [signedLaguerre]

private lemma derivative_signedLaguerre_succ (n : ℕ) :
    derivative (signedLaguerre (n + 1)) = C (n + 1 : ℝ) * laguerreStep (signedLaguerre n) := by
  rw [signedLaguerre, derivative_iterate_laguerreStep, derivative_X_pow_succ,
    iterate_laguerreStep_C_mul, Function.iterate_succ_apply', signedLaguerre]

private lemma X_mul_derivative_signedLaguerre_succ (n : ℕ) :
    X * derivative (signedLaguerre (n + 1)) =
      C (n + 1 : ℝ) * signedLaguerre (n + 1) + C (n + 1 : ℝ) ^ 2 * signedLaguerre n := by
  rw [derivative_signedLaguerre_succ]
  rw [show signedLaguerre (n + 1) = laguerreStep^[n + 1] (X ^ (n + 1)) from rfl,
    pow_succ', iterate_laguerreStep_X_mul, signedLaguerre,
    Function.iterate_succ_apply']
  ring

private lemma signedLaguerre_succ (n : ℕ) :
    signedLaguerre (n + 1) = X * signedLaguerre n - C (n + 1 : ℝ) * signedLaguerre n -
      X * derivative (signedLaguerre n) := by
  cases n with
  | zero => simp [signedLaguerre, laguerreStep]
  | succ n =>
    have h : signedLaguerre (n + 1 + 1) =
        laguerreStep (X * signedLaguerre (n + 1) - C (n + 1 : ℝ) * laguerreStep^[n] (X ^ (n + 1))) := by
      change laguerreStep^[n + 1 + 1] (X ^ (n + 1 + 1)) = _
      rw [pow_succ' X (n + 1), Function.iterate_succ_apply', iterate_laguerreStep_X_mul]
      rfl
    rw [h, laguerreStep_sub, laguerreStep_X_mul, laguerreStep_C_mul]
    rw [show laguerreStep (laguerreStep^[n] (X ^ (n + 1))) = signedLaguerre (n + 1) by
      rw [signedLaguerre, Function.iterate_succ_apply']]
    simp only [laguerreStep, Nat.cast_succ, map_add, map_one]
    ring

private lemma derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = C (n + 1 : ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_C_mul, hermite_succ n]
    push_cast [map_add, map_one]
    ring

private lemma hermite_eval_succ_succ (x : ℝ) (n : ℕ) :
    aeval x (hermite (n + 2)) = x * aeval x (hermite (n + 1)) -
      (n + 1 : ℝ) * aeval x (hermite n) := by
  rw [hermite_succ (n + 1), derivative_hermite_succ]
  simp

private lemma integrableOn_eval_gaussian (p : ℝ[X]) :
    IntegrableOn (fun y : ℝ => p.eval y * Real.exp (-(y ^ 2 / 2))) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    have h := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul c
    simpa [IntegrableOn, eval_monomial, Real.rpow_natCast, neg_div, div_eq_mul_inv, mul_comm, mul_assoc,
      mul_left_comm] using h
  | add p q hp hq =>
    have he : (fun y : ℝ => (p + q).eval y * Real.exp (-(y ^ 2 / 2))) =
        (fun y : ℝ => p.eval y * Real.exp (-(y ^ 2 / 2))) +
          (fun y : ℝ => q.eval y * Real.exp (-(y ^ 2 / 2))) := by
      funext y
      simp [eval_add, add_mul]
    rw [he]
    exact hp.add hq

private lemma gaussianMoment_integrable (u : ℝ) (p : ℝ[X]) :
    IntegrableOn (fun y : ℝ => p.eval (u + y ^ 2) * Real.exp (-(y ^ 2 / 2))) (Ioi 0) := by
  have h := integrableOn_eval_gaussian (p.comp (C u + X ^ 2))
  simp_rw [eval_comp, eval_add, eval_C, eval_pow, eval_X] at h
  exact h

private lemma tendsto_eval_gaussian (p : ℝ[X]) :
    Tendsto (fun y : ℝ => p.eval y * Real.exp (-(y ^ 2 / 2))) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2)
      (by norm_num) (n : ℝ)).mono_left atTop_le_cocompact
    apply (show Tendsto (fun y : ℝ => c * (|y| ^ (n : ℝ) *
        Real.exp (-(1 / 2) * y ^ 2))) atTop (𝓝 0) by simpa only [mul_zero] using h.const_mul c).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [abs_of_nonneg hy, Real.rpow_natCast, eval_monomial]
    rw [show -(1 / 2 : ℝ) * y ^ 2 = -(y ^ 2 / 2) by ring, mul_assoc]
  | add p q hp hq => simpa [eval_add, add_mul] using hp.add hq

private def gaussianMoment (u : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ y in Ioi (0 : ℝ), p.eval (u + y ^ 2) * Real.exp (-(y ^ 2 / 2))
  map_add' p q := by
    simpa [eval_add, add_mul] using
      integral_add (gaussianMoment_integrable u p) (gaussianMoment_integrable u q)
  map_smul' c p := by simp [mul_assoc, integral_const_mul]

private lemma gaussianMoment_C_mul (u c : ℝ) (p : ℝ[X]) :
    gaussianMoment u (C c * p) = c * gaussianMoment u p := by
  simpa only [smul_eq_C_mul, smul_eq_mul] using (gaussianMoment u).map_smul c p

private lemma gaussianMoment_X_mul (u : ℝ) (p : ℝ[X]) :
    gaussianMoment u (X * p) = (u + 1) * gaussianMoment u p +
      2 * gaussianMoment u (X * derivative p) - 2 * u * gaussianMoment u (derivative p) := by
  let q : ℝ[X] := p - (X - C u) * p + C 2 * (X - C u) * derivative p
  have hderiv (y : ℝ) : HasDerivAt
      (fun z : ℝ => z * p.eval (u + z ^ 2) * Real.exp (-(z ^ 2 / 2)))
      (q.eval (u + y ^ 2) * Real.exp (-(y ^ 2 / 2))) y := by
    have hy : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_id y).fun_pow 2
    have hp := p.hasDerivAt (u + y ^ 2)
    have hpy : HasDerivAt (fun z : ℝ => p.eval (u + z ^ 2))
        ((derivative p).eval (u + y ^ 2) * (2 * y)) y := by
      simpa only [Function.comp_def] using hp.comp y (hy.const_add u)
    have he := ((hy.div_const 2).neg).exp
    have hh := ((hasDerivAt_id y).fun_mul hpy).fun_mul he
    convert! hh using 1
    simp [q, eval_sub, eval_mul]
    ring
  have hlim : Tendsto (fun z : ℝ => z * p.eval (u + z ^ 2) * Real.exp (-(z ^ 2 / 2))) atTop (𝓝 0) := by
    have h := tendsto_eval_gaussian (X * p.comp (C u + X ^ 2))
    simp_rw [eval_mul, eval_X, eval_comp, eval_add, eval_C, eval_pow, eval_X] at h
    exact h
  have hq : gaussianMoment u q = 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun y _ => hderiv y)
      (gaussianMoment_integrable u q) hlim
    simpa [gaussianMoment] using h
  have hform : q = p - X * p + C u * p +
      C 2 * (X * derivative p) - C (2 * u) * derivative p := by
    simp only [q, map_mul]
    ring
  rw [hform, map_sub, map_add, map_add, map_sub, gaussianMoment_C_mul,
    gaussianMoment_C_mul, gaussianMoment_C_mul] at hq
  linarith

private lemma gaussianMoment_one_nonneg (u : ℝ) : 0 ≤ gaussianMoment u 1 := by
  apply integral_nonneg
  intro y
  simp [Real.exp_nonneg]

-- The moments of the polynomials and of their derivatives satisfy the
-- recurrences for Hermite squares and products of adjacent Hermite polynomials.
private lemma gaussianMoment_signedLaguerre (x : ℝ) (n : ℕ) :
    gaussianMoment (x ^ 2) (signedLaguerre n) =
      gaussianMoment (x ^ 2) 1 * (aeval x (hermite n)) ^ 2 := by
  let u := x ^ 2
  let M := gaussianMoment u
  let h : ℕ → ℝ := fun n => aeval x (hermite n)
  let c := M 1
  have hs (n : ℕ) : M (signedLaguerre (n + 1)) =
      (u - n) * M (signedLaguerre n) + M (X * derivative (signedLaguerre n)) -
      2 * u * M (derivative (signedLaguerre n)) := by
    dsimp only [M]
    rw [signedLaguerre_succ, map_sub, map_sub, gaussianMoment_C_mul, gaussianMoment_X_mul]
    ring
  have hd (n : ℕ) : M (derivative (signedLaguerre (n + 1))) =
      (n + 1 : ℝ) * (M (signedLaguerre n) - M (derivative (signedLaguerre n))) := by
    simp only [M, derivative_signedLaguerre_succ, gaussianMoment_C_mul, laguerreStep, map_sub]
  have hx (n : ℕ) : M (X * derivative (signedLaguerre (n + 1))) =
      (n + 1 : ℝ) * M (signedLaguerre (n + 1)) + (n + 1 : ℝ) ^ 2 * M (signedLaguerre n) := by
    rw [X_mul_derivative_signedLaguerre_succ, map_add, ← map_pow]
    simp only [M, gaussianMoment_C_mul]
  have h0 : M (signedLaguerre 0) = c * h 0 ^ 2 := by simp [c, h, signedLaguerre_zero]
  have h1 : M (signedLaguerre 1) = c * h 1 ^ 2 := by
    rw [hs 0]
    simp [signedLaguerre_zero, c, u, h, mul_comm]
  have hh (n : ℕ) : h (n + 2) = x * h (n + 1) - (n + 1 : ℝ) * h n :=
    hermite_eval_succ_succ x n
  have ha (n : ℕ) : M (signedLaguerre n) = c * h n ^ 2 ∧
      M (signedLaguerre (n + 1)) = c * h (n + 1) ^ 2 ∧
      u * M (derivative (signedLaguerre (n + 1))) = c * x * (n + 1 : ℝ) * h (n + 1) * h n := by
    induction n with
    | zero =>
      refine ⟨h0, h1, ?_⟩
      rw [hd 0]
      simp [signedLaguerre_zero, c, u, h, pow_two, mul_assoc, mul_comm]
    | succ n ih =>
      rcases ih with ⟨ih0, ih1, ihd⟩
      refine ⟨ih1, ?_, ?_⟩
      · rw [hs (n + 1), hx, hh, ih0, ih1]
        push_cast
        linear_combination -2 * ihd
      · rw [hd (n + 1), hh, ih1]
        push_cast
        linear_combination -((n : ℝ) + 2) * ihd
  exact (ha n).1

private def abelKernel (x : ℝ) : ℝ := (Real.sqrt x)⁻¹

private lemma measurable_abelKernel : Measurable abelKernel := by
  unfold abelKernel
  fun_prop

private lemma abelKernel_nonneg (x : ℝ) : 0 ≤ abelKernel x := by
  unfold abelKernel
  positivity

private lemma abelKernel_of_nonpos {x : ℝ} (hx : x ≤ 0) : abelKernel x = 0 := by
  simp [abelKernel, Real.sqrt_eq_zero_of_nonpos hx]

private lemma abelKernel_mul (a b : ℝ) (ha : 0 ≤ a) :
    abelKernel (a * b) = abelKernel a * abelKernel b := by
  simp [abelKernel, Real.sqrt_mul ha, mul_comm]

-- The change of variable x = t z²/(1+z²) removes both square-root singularities.
private lemma abel_substitution {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    ((∫ x in Ioo 0 t, abelKernel x * abelKernel (t - x) * g x) =
      ∫ z in Ioi (0 : ℝ), 2 / (1 + z ^ 2) * g (t * z ^ 2 / (1 + z ^ 2))) ∧
    (IntegrableOn (fun x => abelKernel x * abelKernel (t - x) * g x) (Ioo 0 t) ↔
      IntegrableOn (fun z : ℝ => 2 / (1 + z ^ 2) * g (t * z ^ 2 / (1 + z ^ 2))) (Ioi 0)) := by
  let f : ℝ → ℝ := fun z => t * z ^ 2 / (1 + z ^ 2)
  let f' : ℝ → ℝ := fun z => 2 * t * z / (1 + z ^ 2) ^ 2
  have hf' (z : ℝ) (_ : z ∈ Ioi (0 : ℝ)) : HasDerivWithinAt f (f' z) (Ioi 0) z := by
    have hz : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_id z).fun_pow 2
    apply HasDerivAt.hasDerivWithinAt
    convert! (hsq.const_mul t).div (hsq.const_add 1) hz using 1
    dsimp [f']
    ring
  have hsub (z : ℝ) : t - f z = t / (1 + z ^ 2) := by
    have hz : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp [f]
    field_simp
    ring
  have hinj : InjOn f (Ioi 0) := by
    intro x hx y hy he
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have hh := congrArg (fun z : ℝ => t - z) he
    simp only [hsub] at hh
    have he' := (div_eq_div_iff (by positivity) (by positivity)).mp hh
    have hsq : x ^ 2 = y ^ 2 := by
      exact mul_left_cancel₀ ht.ne' (by linear_combination -he')
    have hp := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq hx'.le, Real.sqrt_sq hy'.le] using hp
  have himg : f '' Ioi 0 = Ioo 0 t := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : 0 < z := hz
      exact ⟨by dsimp [f]; positivity, sub_pos.mp (hsub z ▸ by positivity)⟩
    · intro hx
      have hd : 0 < t - x := sub_pos.mpr hx.2
      let z := Real.sqrt (x / (t - x))
      have hpos : 0 < z := Real.sqrt_pos.2 (div_pos hx.1 hd)
      have hz : z ^ 2 = x / (t - x) := Real.sq_sqrt (div_pos hx.1 hd).le
      have hfz : f z = x := by
        change t * z ^ 2 / (1 + z ^ 2) = x
        have hden : 0 < 1 + x / (t - x) := add_pos zero_lt_one (div_pos hx.1 hd)
        rw [hz, div_eq_iff hden.ne']
        field_simp
        ring
      exact ⟨z, hpos, hfz⟩
  have he : EqOn (fun z => |f' z| • (abelKernel (f z) * abelKernel (t - f z) * g (f z)))
      (fun z => 2 / (1 + z ^ 2) * g (f z)) (Ioi 0) := by
    intro z hz
    have hz' : 0 < z := hz
    have hp : 0 < f' z := by dsimp [f']; positivity
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have hd : Real.sqrt (1 + z ^ 2) ≠ 0 := by positivity
    simp only [smul_eq_mul, abs_of_pos hp, hsub, abelKernel, f, f',
      Real.sqrt_div (mul_nonneg ht.le (sq_nonneg z)), Real.sqrt_mul ht.le, Real.sqrt_sq hz'.le,
      Real.sqrt_div ht.le]
    field_simp
    rw [Real.sq_sqrt ht.le, Real.sq_sqrt (by positivity : 0 ≤ 1 + z ^ 2)]
    ring
  constructor
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj]
    exact setIntegral_congr_fun measurableSet_Ioi he
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hinj]
    exact integrableOn_congr_fun he measurableSet_Ioi

private lemma abel_product_supported (t : ℝ) (g : ℝ → ℝ) :
    (Ioo 0 t).indicator (fun x => abelKernel x * abelKernel (t - x) * g x) =
      fun x => abelKernel x * abelKernel (t - x) * g x := by
  funext x
  by_cases hx : x ∈ Ioo 0 t
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    by_cases h0 : 0 < x
    · have htx : t ≤ x := le_of_not_gt (fun h => hx ⟨h0, h⟩)
      simp [abelKernel_of_nonpos (sub_nonpos.mpr htx)]
    · simp [abelKernel_of_nonpos (le_of_not_gt h0)]

private lemma abel_product (t : ℝ) :
    Integrable (fun x => abelKernel x * abelKernel (t - x)) ∧
      (∫ x, abelKernel x * abelKernel (t - x)) = if 0 < t then Real.pi else 0 := by
  have hg := abel_product_supported t (fun _ => 1)
  simp only [mul_one] at hg
  by_cases ht : 0 < t
  · have hs := abel_substitution ht (fun _ => 1)
    simp only [mul_one] at hs
    have hIn : IntegrableOn (fun z : ℝ => 2 / (1 + z ^ 2)) (Ioi 0) := by
      simpa only [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul 2).integrableOn
    constructor
    · rw [← hg, integrable_indicator_iff measurableSet_Ioo]
      exact hs.2.mpr hIn
    · rw [if_pos ht, ← hg, integral_indicator measurableSet_Ioo, hs.1]
      simp [integral_const_mul, div_eq_mul_inv]
      ring
  · rw [← hg, Ioo_eq_empty_of_le (le_of_not_gt ht)]
    simp [ht]

private lemma abel_product_shift (u v : ℝ) :
    Integrable (fun x => abelKernel (u - x) * abelKernel (x - v)) ∧
      (∫ x, abelKernel (u - x) * abelKernel (x - v)) =
        if v < u then Real.pi else 0 := by
  have he : (fun x => abelKernel (u - x) * abelKernel (x - v)) =
      fun x => (fun y => abelKernel y * abelKernel (u - v - y)) (x - v) := by
    funext x
    dsimp only
    rw [show u - v - (x - v) = u - x by ring, mul_comm]
  rw [he]
  have h := abel_product (u - v)
  constructor
  · exact h.1.comp_sub_right v
  · calc
      (∫ x, (fun y => abelKernel y * abelKernel (u - v - y)) (x - v)) =
          ∫ x, abelKernel x * abelKernel (u - v - x) := by
        simpa only [sub_eq_add_neg] using
          integral_add_right_eq_self (fun y => abelKernel y * abelKernel (u - v - y)) (-v)
      _ = _ := by simpa only [sub_pos] using h.2

private lemma abel_weighted {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    Integrable (fun x => abelKernel (t - x) * (abelKernel x / (c + x))) ∧
    (∫ x, abelKernel (t - x) * (abelKernel x / (c + x))) =
      Real.pi / (Real.sqrt c * Real.sqrt (c + t)) := by
  let b := Real.sqrt ((c + t) / c)
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos (add_pos hc ht) hc)
  have hb2 : b ^ 2 = (c + t) / c := Real.sq_sqrt (div_pos (add_pos hc ht) hc).le
  have hs := abel_substitution ht (fun x => (c + x)⁻¹)
  have he : EqOn (fun z : ℝ => 2 / (1 + z ^ 2) * (c + t * z ^ 2 / (1 + z ^ 2))⁻¹)
      (fun z => (2 / c) * (1 + (b * z) ^ 2)⁻¹) (Ioi 0) := by
    intro z hz
    have hz' : 0 < z := hz
    have hp : 0 < c + t * z ^ 2 / (1 + z ^ 2) := by positivity
    dsimp only
    rw [mul_pow, hb2]
    have hc' : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hInt : IntegrableOn (fun z : ℝ => (1 + (b * z) ^ 2)⁻¹) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun z : ℝ => (1 + z ^ 2)⁻¹) 0 hb, mul_zero]
    exact integrable_inv_one_add_sq.integrableOn
  have hg := abel_product_supported t (fun x => (c + x)⁻¹)
  have hre : (fun x => abelKernel (t - x) * (abelKernel x / (c + x))) =
      fun x => abelKernel x * abelKernel (t - x) * (c + x)⁻¹ := by
    funext x
    ring
  rw [hre, ← hg, integrable_indicator_iff measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    hs.2, hs.1]
  constructor
  · rw [integrableOn_congr_fun he measurableSet_Ioi]
    exact hInt.const_mul _
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul]
    rw [integral_comp_mul_left_Ioi (fun z : ℝ => (1 + z ^ 2)⁻¹) 0 hb]
    simp only [mul_zero, smul_eq_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    dsimp [b]
    rw [Real.sqrt_div (add_pos hc ht).le]
    field_simp
    nlinarith only [Real.sq_sqrt hc.le]

private lemma integrable_mul_kernel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {k : α × ℝ → ℝ} {C : ℝ} (hf : Measurable f) (hfi : Integrable f μ)
    (hk : Measurable k) (hkn : ∀ z, 0 ≤ k z)
    (hki : ∀ a, Integrable (fun x => k (a, x)) ∧ (∫ x, k (a, x)) ≤ C) :
    Integrable (fun z : α × ℝ => f z.1 * k z) (μ.prod volume) := by
  have hm : Measurable (fun z : α × ℝ => f z.1 * k z) := (hf.comp measurable_fst).mul hk
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun a => (hki a).1.const_mul (f a), ?_⟩
  refine ((hfi.norm).mul_const C).mono' (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (ae_of_all _ fun a => ?_)
  have he (x : ℝ) : ‖f a * k (a, x)‖ = ‖f a‖ * k (a, x) := by
    rw [norm_mul, Real.norm_of_nonneg (hkn (a, x))]
  simp_rw [he, integral_const_mul]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun x => hkn (a, x)))]
  exact mul_le_mul_of_nonneg_left (hki a).2 (norm_nonneg _)

private def abelTransform (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t, f t * abelKernel (t - u)

-- On the negative half-line the Abel transform is a positive average of its values on (0,∞).
private lemma abelTransform_neg_nonneg {f : ℝ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (h0 : ∀ t ≤ 0, f t = 0) (hpos : ∀ x > 0, 0 ≤ abelTransform f x) {c : ℝ} (hc : 0 < c) :
    0 ≤ abelTransform f (-c) := by
  let w : ℝ → ℝ := fun x => abelKernel x / (c + x)
  let k : ℝ × ℝ → ℝ := fun z => abelKernel (z.1 - z.2) * w z.2
  let F : ℝ → ℝ → ℝ := fun t x => f t * k (t, x)
  have hw (x : ℝ) : 0 ≤ w x := by
    by_cases hx : 0 < x
    · exact div_nonneg (abelKernel_nonneg x) (by linarith)
    · simp [w, abelKernel_of_nonpos (le_of_not_gt hx)]
  have hk : Measurable k := by
    change Measurable (fun z : ℝ × ℝ => abelKernel (z.1 - z.2) * (abelKernel z.2 / (c + z.2)))
    exact (measurable_abelKernel.comp (measurable_fst.sub measurable_snd)).mul
      ((measurable_abelKernel.comp measurable_snd).div (measurable_const.add measurable_snd))
  have hkn (z : ℝ × ℝ) : 0 ≤ k z := mul_nonneg (abelKernel_nonneg _) (hw _)
  have hki (t : ℝ) : Integrable (fun x => k (t, x)) ∧ (∫ x, k (t, x)) ≤ Real.pi / c := by
    by_cases ht : 0 < t
    · refine ⟨(abel_weighted ht hc).1, ?_⟩
      change (∫ x, abelKernel (t - x) * (abelKernel x / (c + x))) ≤ Real.pi / c
      rw [(abel_weighted ht hc).2]
      have hs := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := c) ht.le)
      have hden := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg c)
      rw [← pow_two, Real.sq_sqrt hc.le] at hden
      exact div_le_div_of_nonneg_left Real.pi_pos.le hc hden
    · have hzero : (fun x => k (t, x)) = fun _ => 0 := by
        funext x
        by_cases hx : 0 < x
        · have htx : t - x ≤ 0 := by linarith [le_of_not_gt ht]
          simp [k, abelKernel_of_nonpos htx]
        · simp [k, w, abelKernel_of_nonpos (le_of_not_gt hx)]
      simp [hzero, div_nonneg Real.pi_pos.le hc.le]
  have hF : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod volume) :=
    integrable_mul_kernel hf hfi hk hkn hki
  have hEq (t : ℝ) : f t * abelKernel (t - (-c)) =
      (Real.sqrt c / Real.pi) * ∫ x, F t x := by
    by_cases ht : 0 < t
    · simp only [F, k, w, integral_const_mul]
      rw [(abel_weighted ht hc).2]
      simp only [abelKernel, sub_neg_eq_add]
      have hc' : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
      have hct : Real.sqrt (c + t) ≠ 0 := (Real.sqrt_pos.2 (add_pos hc ht)).ne'
      rw [add_comm t c]
      field_simp [Real.pi_ne_zero]
    · simp [F, h0 t (le_of_not_gt ht)]
  have hAbel : abelTransform f (-c) = (Real.sqrt c / Real.pi) *
      ∫ x, w x * abelTransform f x := by
    calc
      abelTransform f (-c) = (Real.sqrt c / Real.pi) * ∫ t, ∫ x, F t x := by
        rw [abelTransform, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ hEq)
      _ = (Real.sqrt c / Real.pi) * ∫ x, ∫ t, F t x := by
        rw [integral_integral_swap hF]
      _ = _ := by
        congr 1
        apply integral_congr_ae (ae_of_all _ fun x => ?_)
        change (∫ t, f t * (abelKernel (t - x) * w x)) =
          w x * ∫ t, f t * abelKernel (t - x)
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [hAbel]
  refine mul_nonneg (div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le) (integral_nonneg fun x => ?_)
  by_cases hx : 0 < x
  · exact mul_nonneg (hw x) (hpos x hx)
  · simp [w, abelKernel_of_nonpos (le_of_not_gt hx)]

private def laguerreDensity (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * (signedLaguerre n).eval (2 * t) / (n.factorial : ℝ)

private lemma laguerreDensity_eq (n : ℕ) (t : ℝ) :
    laguerreDensity n t = Real.exp (-t) * (-1 : ℝ) ^ n * (laguerre n).eval (2 * t) := by
  have h := congrArg (eval (2 * t)) (laguerre_of_signed n)
  simp only [eval_mul, eval_C, eval_pow, eval_neg, eval_one] at h
  calc
    laguerreDensity n t = Real.exp (-t) * ((1 / (n.factorial : ℝ)) * (signedLaguerre n).eval (2 * t)) := by
      unfold laguerreDensity
      ring
    _ = _ := by rw [h]; ring

private def supportedDensity (n : ℕ) : ℝ → ℝ := (Ioi 0).indicator (laguerreDensity n)

private lemma measurable_supportedDensity (n : ℕ) : Measurable (supportedDensity n) := by
  unfold supportedDensity laguerreDensity
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

private lemma integrableOn_eval_exp (p : ℝ[X]) :
    IntegrableOn (fun t : ℝ => p.eval t * Real.exp (-t)) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (b := 1) (s := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one zero_lt_one).const_mul c
    simpa [IntegrableOn, eval_monomial, Real.rpow_natCast, Real.rpow_one, mul_assoc] using h
  | add p q hp hq =>
    have he : (fun t : ℝ => (p + q).eval t * Real.exp (-t)) =
        (fun t : ℝ => p.eval t * Real.exp (-t)) + (fun t : ℝ => q.eval t * Real.exp (-t)) := by
      funext t
      simp [eval_add, add_mul]
    rw [he]
    exact hp.add hq

private lemma integrable_supportedDensity (n : ℕ) : Integrable (supportedDensity n) := by
  rw [supportedDensity, integrable_indicator_iff measurableSet_Ioi]
  have h := (integrableOn_eval_exp ((signedLaguerre n).comp (C 2 * X))).div_const (n.factorial : ℝ)
  simp_rw [eval_comp, eval_mul, eval_C, eval_X] at h
  change Integrable (fun t => Real.exp (-t) * (signedLaguerre n).eval (2 * t) /
    (n.factorial : ℝ)) (volume.restrict (Ioi 0))
  simpa only [mul_comm (Real.exp _)] using h

private lemma abelTransform_supportedDensity_nonneg_of_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ abelTransform (supportedDensity n) u := by
  let f : ℝ → ℝ := fun y => u + y ^ 2 / 2
  have hf' (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) : HasDerivWithinAt f y (Ioi 0) y := by
    have h : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_id y).fun_pow 2
    have hh := (h.div_const 2).const_add u
    have he : 2 * y / 2 = y := by ring
    rw [he] at hh
    exact hh.hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := by
    intro x hx y hy he
    have hx' : 0 ≤ x := le_of_lt hx
    have hy' : 0 ≤ y := le_of_lt hy
    have he' : x ^ 2 = y ^ 2 := by dsimp [f] at he; linarith
    simpa [Real.sqrt_sq hx', Real.sqrt_sq hy'] using congrArg Real.sqrt he'
  have himg : f '' Ioi 0 = Ioi u := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : 0 < y := hy
      change u < u + y ^ 2 / 2
      exact lt_add_of_pos_right _ (by positivity)
    · intro ht
      have ht' : 0 < t - u := sub_pos.mpr ht
      let y := Real.sqrt (2 * (t - u))
      have hysq : y ^ 2 = 2 * (t - u) := Real.sq_sqrt (by positivity)
      refine ⟨y, ?_, ?_⟩
      · change 0 < Real.sqrt (2 * (t - u))
        exact Real.sqrt_pos.2 (by positivity)
      · dsimp only [f]
        rw [hysq]
        ring
  have hs : abelTransform (supportedDensity n) u =
      ∫ t in Ioi u, laguerreDensity n t * abelKernel (t - u) := by
    rw [abelTransform, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioi u
    · rw [indicator_of_mem ht, supportedDensity, indicator_of_mem]
      exact lt_of_le_of_lt hu ht
    · have htu : t - u ≤ 0 := sub_nonpos.mpr (le_of_not_gt ht)
      simp [indicator_of_notMem ht, abelKernel_of_nonpos htu]
  let C := Real.sqrt 2 * Real.exp (-u) / (n.factorial : ℝ)
  have he : EqOn (fun y : ℝ => |y| • (laguerreDensity n (f y) * abelKernel (f y - u)))
      (fun y : ℝ => C * ((signedLaguerre n).eval (2 * u + y ^ 2) * Real.exp (-(y ^ 2 / 2))))
      (Ioi 0) := by
    intro y hy
    have hy' : 0 < y := hy
    have hsqrt : Real.sqrt (y ^ 2 / 2) = y / Real.sqrt 2 := by
      rw [Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy'.le]
    have h₂ : (Real.sqrt 2) ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [smul_eq_mul, laguerreDensity, abelKernel, f, abs_of_pos hy', C]
    rw [add_sub_cancel_left, hsqrt, show 2 * (u + y ^ 2 / 2) = 2 * u + y ^ 2 by ring,
      neg_add, Real.exp_add]
    field_simp
  rw [hs, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj,
    setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul]
  change 0 ≤ C * gaussianMoment (2 * u) (signedLaguerre n)
  have h := gaussianMoment_signedLaguerre (Real.sqrt (2 * u)) n
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * u)] at h
  rw [h]
  exact mul_nonneg (by dsimp [C]; positivity) <|
    mul_nonneg (gaussianMoment_one_nonneg _) (sq_nonneg _)

private lemma abelTransform_supportedDensity_nonneg (n : ℕ) (u : ℝ) :
    0 ≤ abelTransform (supportedDensity n) u := by
  rcases le_or_gt 0 u with hu | hu
  · exact abelTransform_supportedDensity_nonneg_of_nonneg n hu
  · have h := abelTransform_neg_nonneg (measurable_supportedDensity n) (integrable_supportedDensity n)
      (fun t ht => indicator_of_notMem (not_lt.mpr ht) _) (fun x hx =>
        abelTransform_supportedDensity_nonneg_of_nonneg n hx.le) (neg_pos.mpr hu)
    simpa only [neg_neg] using h

private lemma abelKernel_scaled (t x : ℝ) {a : ℝ} (ha : 0 < a) :
    abelKernel (t / a - x) = Real.sqrt a * abelKernel (t - a * x) := by
  have h : a * (t / a - x) = t - a * x := by
    field_simp
  rw [← h, abelKernel_mul _ _ ha.le, ← mul_assoc]
  simp [abelKernel, (Real.sqrt_pos.2 ha).ne']

-- The convolution of the two Abel kernels is π times the indicator of the half-plane.
private lemma integral_halfplane_nonneg {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f) (hgi : Integrable g) (hfA : ∀ x, 0 ≤ abelTransform f x)
    (hgA : ∀ x, 0 ≤ abelTransform g x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (T : ℝ) :
    0 ≤ ∫ p in {p : ℝ × ℝ | T < p.1 / a + p.2 / b}, f p.1 * g p.2 := by
  let D : Set (ℝ × ℝ) := {p | T < p.1 / a + p.2 / b}
  let A : ℝ × ℝ → ℝ := fun p => f p.1 * g p.2
  let k : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    abelKernel (z.1.1 / a - z.2) * abelKernel (z.2 - (T - z.1.2 / b))
  have hD : MeasurableSet D := measurableSet_lt measurable_const (by fun_prop)
  have hA : Measurable A := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hAi : Integrable A := by
    rw [Measure.volume_eq_prod]
    exact hfi.mul_prod hgi
  have hk : Measurable k := by
    dsimp [k]
    exact (measurable_abelKernel.comp (by fun_prop)).mul (measurable_abelKernel.comp (by fun_prop))
  have hkn (z : (ℝ × ℝ) × ℝ) : 0 ≤ k z := mul_nonneg (abelKernel_nonneg _) (abelKernel_nonneg _)
  have hki (p : ℝ × ℝ) : Integrable (fun x => k (p, x)) ∧
      (∫ x, k (p, x)) = if p ∈ D then Real.pi else 0 := by
    have hc : T - p.2 / b < p.1 / a ↔ p ∈ D := by
      change T - p.2 / b < p.1 / a ↔ T < p.1 / a + p.2 / b
      exact sub_lt_iff_lt_add
    simpa only [k, hc] using abel_product_shift (p.1 / a) (T - p.2 / b)
  have hI : Integrable (fun z : (ℝ × ℝ) × ℝ => A z.1 * k z)
      ((volume : Measure (ℝ × ℝ)).prod volume) := by
    refine integrable_mul_kernel (C := Real.pi) hA hAi hk hkn fun p => ⟨(hki p).1, ?_⟩
    rw [(hki p).2]
    split_ifs
    · exact le_rfl
    · exact Real.pi_pos.le
  have hEq : Real.pi * (∫ p in D, A p) = ∫ x, ∫ p, A p * k (p, x) := by
    calc
      Real.pi * (∫ p in D, A p) = ∫ p, ∫ x, A p * k (p, x) := by
        rw [← integral_indicator hD, ← integral_const_mul]
        apply integral_congr_ae (ae_of_all _ fun p => ?_)
        rw [integral_const_mul, (hki p).2]
        by_cases hp : p ∈ D
        · simp [hp, mul_comm]
        · simp [hp]
      _ = _ := integral_integral_swap hI
  have hInner (x : ℝ) : (∫ p, A p * k (p, x)) =
      (Real.sqrt a * Real.sqrt b) * (abelTransform f (a * x) * abelTransform g (b * (T - x))) := by
    calc
      (∫ p, A p * k (p, x)) = (Real.sqrt a * Real.sqrt b) *
          ∫ p : ℝ × ℝ, (f p.1 * abelKernel (p.1 - a * x)) *
            (g p.2 * abelKernel (p.2 - b * (T - x))) := by
        rw [← integral_const_mul]
        apply integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only [A, k]
        rw [show x - (T - p.2 / b) = p.2 / b - (T - x) by ring,
          abelKernel_scaled p.1 x ha, abelKernel_scaled p.2 (T - x) hb]
        ring
      _ = _ := by
        rw [Measure.volume_eq_prod]
        congr 1
        exact integral_prod_mul (fun t => f t * abelKernel (t - a * x))
          (fun t => g t * abelKernel (t - b * (T - x)))
  have hnonneg : 0 ≤ Real.pi * (∫ p in D, A p) := by
    rw [hEq]
    apply integral_nonneg
    intro x
    change 0 ≤ ∫ p, A p * k (p, x)
    rw [hInner]
    exact mul_nonneg (by positivity) (mul_nonneg (hfA _) (hgA _))
  exact nonneg_of_mul_nonneg_right hnonneg Real.pi_pos

private lemma halfplane_boundary_ae {a b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 / a + p.2 / b ≠ 1 := by
  have hform : Measurable (fun p : ℝ × ℝ => p.1 / a + p.2 / b) := by fun_prop
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 / a + p.2 / b ≠ 1} := by
    exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (measurableSet_eq_fun hform measurable_const).compl)
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hmeas]
  have hae (x : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hae 0] with x hx
  filter_upwards [hae 0, hae (b * (1 - x / a))] with y hy hy'
  refine ⟨hx, hy, fun h => hy' ?_⟩
  have he : y / b = 1 - x / a := by linarith
  rw [mul_comm b, ← div_eq_iff hb]
  exact he

private lemma K_eq_integral_halfplane (n m : ℕ) {a b : ℝ} (hb : b ≠ 0) :
    K n m a b = ∫ p in {p : ℝ × ℝ | 1 < p.1 / a + p.2 / b},
      supportedDensity n p.1 * supportedDensity m p.2 := by
  have hform : Measurable (fun p : ℝ × ℝ => p.1 / a + p.2 / b) := by fun_prop
  have hD : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 ≤ p.1 / a + p.2 / b} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_const hform))
  have hs : MeasurableSet {p : ℝ × ℝ | 1 < p.1 / a + p.2 / b} :=
    measurableSet_lt measurable_const hform
  rw [K, ← integral_indicator hD, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [halfplane_boundary_ae (a := a) hb] with p hp
  have hx : 0 ≤ p.1 ↔ 0 < p.1 := ⟨fun h => lt_of_le_of_ne h hp.1.symm, le_of_lt⟩
  have hy : 0 ≤ p.2 ↔ 0 < p.2 := ⟨fun h => lt_of_le_of_ne h hp.2.1.symm, le_of_lt⟩
  have hz : 1 ≤ p.1 / a + p.2 / b ↔ 1 < p.1 / a + p.2 / b :=
    ⟨fun h => lt_of_le_of_ne h hp.2.2.symm, le_of_lt⟩
  simp only [indicator_apply, mem_ofPred_eq, supportedDensity, mem_Ioi, hx, hy, hz]
  by_cases h₁ : 0 < p.1 <;> by_cases h₂ : 0 < p.2 <;> by_cases h₃ : 1 < p.1 / a + p.2 / b <;>
    simp [h₁, h₂, h₃, laguerreDensity_eq, sub_eq_add_neg, Real.exp_add]
  ring

end

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_364908.main := by
  intro n m a b ha hb
  rw [K_eq_integral_halfplane n m hb.ne']
  exact integral_halfplane_nonneg (measurable_supportedDensity n) (measurable_supportedDensity m)
    (integrable_supportedDensity n) (integrable_supportedDensity m)
    (abelTransform_supportedDensity_nonneg n) (abelTransform_supportedDensity_nonneg m) ha hb 1
