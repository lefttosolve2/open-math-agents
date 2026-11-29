import OMAStatements.S_oeis_a143991
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Proof of OEIS A143991

We show that for every `n > 0`, both the `n`-th Taylor coefficient `gCoeff n` of
`G(x) = exp(1 - √(1 - x))` and the normalized integral
`scaledIntegral n = (e / π) * ∫ x, cos x / (1 + x^2)^n` are rational numbers with the same
reduced numerator.

The proof proceeds in three steps via the reverse Bessel sequence `θ : ℕ → ℕ` defined by
`θ 0 = 1`, `θ 1 = 2`, `θ (m + 2) = (2 * m + 3) * θ (m + 1) + θ m`:

1. Differentiating the ODE `4 * (1 - x) * G''(x) - 2 * G'(x) = G(x)` on `(-∞, 1)` gives
   `iteratedDeriv (m + 1) G 0 = θ m / 2 ^ (m + 1)`, hence
   `gCoeff n = θ (n - 1) / (2 ^ n * n!)`.
2. Fourier inversion on `exp(-|x|)` and `(1 + |x|) * exp(-|x|)` gives the base cases `n = 1, 2`
   of `scaledIntegral n = θ (n - 1) / (2 ^ (n - 1) * (n - 1)!)`, and two integrations by parts on
   `ℝ` yield the recurrence `4 * n * (n - 1) * K (n + 1) = 2 * (n - 1) * (2 * n - 1) * K n + K (n - 1)`.
3. Comparing the reduced numerators of `θ (n - 1) / (2 ^ n * n!)` and
   `θ (n - 1) / (2 ^ (n - 1) * (n - 1)!)` reduces to `gcd (θ (n - 1)) (2 * n * D) = gcd (θ (n - 1)) D`
   for `n ≥ 2`, which follows from `¬ (4 ∣ θ m)` (via `θ m % 4` having period 3) and
   `θ (n - 1) ≡ 1 [MOD p]` for every odd prime `p ∣ n` (via the closed form
   `θ m = ∑ k ≤ m, (m + k).choose (2 * k) * (2 * k - 1)!!` and Legendre's formula).
-/

namespace OMA.P_oeis_a143991

open MeasureTheory Filter Real
open scoped Topology FourierTransform Nat

/-- Reverse Bessel sequence `θ m = θ_m(1)`: `1, 2, 7, 37, 266, ...`. -/
def theta : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | m + 2 => (2 * m + 3) * theta (m + 1) + theta m

lemma theta_pos : ∀ m : ℕ, 0 < theta m
  | 0 => by simp [theta]
  | 1 => by simp [theta]
  | m + 2 => by
      have h1 := theta_pos (m + 1)
      have h2 := theta_pos m
      simp only [theta]
      omega

/-! ### Part 1: Taylor coefficients `gCoeff n` via the ODE for `G` -/

section GeneratingFunction

open OMA.S_oeis_a143991

private lemma contDiffAt_G {x : ℝ} (hx : x < 1) : ContDiffAt ℝ ⊤ G x := by
  unfold G
  have h1 : 1 - x ≠ 0 := by linarith
  have hsub : ContDiffAt ℝ ⊤ (fun y : ℝ => 1 - y) x :=
    contDiffAt_const.sub contDiffAt_id
  have hsqrt : ContDiffAt ℝ ⊤ (fun y : ℝ => Real.sqrt (1 - y)) x :=
    (contDiffAt_sqrt h1).comp x hsub
  exact Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.sub hsqrt)

private lemma contDiffOn_G : ContDiffOn ℝ ⊤ G (Set.Iio 1) :=
  fun _ hx => (contDiffAt_G hx).contDiffWithinAt

private lemma hasDerivAt_G {x : ℝ} (hx : x < 1) :
    HasDerivAt G (G x / (2 * Real.sqrt (1 - x))) x := by
  have hpos : 0 < 1 - x := by linarith
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y)) (-1 / (2 * Real.sqrt (1 - x))) x := by
    have h := (Real.hasDerivAt_sqrt hpos.ne').comp x hsub
    refine h.congr_deriv ?_
    ring
  have hexp := (Real.hasDerivAt_exp (1 - Real.sqrt (1 - x))).comp x (hsqrt.const_sub (1 : ℝ))
  refine hexp.congr_deriv ?_
  unfold G
  ring

private lemma deriv_G_eq {x : ℝ} (hx : x < 1) :
    deriv G x = G x / (2 * Real.sqrt (1 - x)) :=
  (hasDerivAt_G hx).deriv

private lemma hasDerivAt_deriv_G {x : ℝ} (hx : x < 1) :
    HasDerivAt (deriv G) ((G x + 2 * deriv G x) / (4 * (1 - x))) x := by
  have hpos : 0 < 1 - x := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr hpos
  have hsq_ne : Real.sqrt (1 - x) ≠ 0 := hsq_pos.ne'
  have hsq_sq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt hpos.le
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y)) (-1 / (2 * Real.sqrt (1 - x))) x := by
    have h := (Real.hasDerivAt_sqrt hpos.ne').comp x hsub
    refine h.congr_deriv ?_
    ring
  have hdenom : HasDerivAt (fun y : ℝ => 2 * Real.sqrt (1 - y))
      (2 * (-1 / (2 * Real.sqrt (1 - x)))) x := hsqrt.const_mul 2
  have hquot : HasDerivAt (fun y : ℝ => G y / (2 * Real.sqrt (1 - y)))
      ((G x / (2 * Real.sqrt (1 - x)) * (2 * Real.sqrt (1 - x)) -
        G x * (2 * (-1 / (2 * Real.sqrt (1 - x))))) / (2 * Real.sqrt (1 - x)) ^ 2) x :=
    (hasDerivAt_G hx).div hdenom (by positivity)
  have hcongr : deriv G =ᶠ[𝓝 x] fun y : ℝ => G y / (2 * Real.sqrt (1 - y)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact deriv_G_eq hy
  refine (hquot.congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [deriv_G_eq hx]
  have h1x : 1 - x ≠ 0 := hpos.ne'
  field_simp [hsq_ne, h1x]
  rw [hsq_sq]
  ring

private lemma G_ode_base {x : ℝ} (hx : x < 1) :
    4 * (1 - x) * iteratedDeriv 2 G x - 2 * iteratedDeriv 1 G x = iteratedDeriv 0 G x := by
  have h1 : iteratedDeriv 0 G x = G x := by simp
  have h2 : iteratedDeriv 1 G x = deriv G x := by simp
  have h3 : iteratedDeriv 2 G x = deriv (deriv G) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h1, h2, h3, (hasDerivAt_deriv_G hx).deriv]
  have h1x : 1 - x ≠ 0 := by linarith
  field_simp [h1x]
  ring

private lemma differentiableAt_iteratedDeriv_G {x : ℝ} (hx : x < 1) (n : ℕ) :
    DifferentiableAt ℝ (iteratedDeriv n G) x := by
  have hdo : DifferentiableOn ℝ (iteratedDerivWithin n G (Set.Iio 1)) (Set.Iio 1) :=
    contDiffOn_G.differentiableOn_iteratedDerivWithin (by simp) isOpen_Iio.uniqueDiffOn
  have hda : DifferentiableAt ℝ (iteratedDerivWithin n G (Set.Iio 1)) x :=
    (hdo x hx).differentiableAt (isOpen_Iio.mem_nhds hx)
  refine hda.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact (iteratedDerivWithin_eq_iteratedDeriv isOpen_Iio.uniqueDiffOn
    ((contDiffAt_G hy).of_le le_top) hy).symm

private lemma G_ode_iterated : ∀ k : ℕ, ∀ x : ℝ, x < 1 →
    4 * (1 - x) * iteratedDeriv (k + 2) G x - (4 * (k : ℝ) + 2) * iteratedDeriv (k + 1) G x =
      iteratedDeriv k G x
  | 0, x, hx => by
      simpa using G_ode_base hx
  | k + 1, x, hx => by
      have ih_ev :
          (fun y : ℝ => 4 * (1 - y) * iteratedDeriv (k + 2) G y -
            (4 * (k : ℝ) + 2) * iteratedDeriv (k + 1) G y) =ᶠ[𝓝 x]
          iteratedDeriv k G := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact G_ode_iterated k y hy
      have hderiv_iter : ∀ n : ℕ, HasDerivAt (iteratedDeriv n G) (iteratedDeriv (n + 1) G x) x := by
        intro n
        rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv_G hx n).hasDerivAt
      have h1 : HasDerivAt (fun y : ℝ => 4 * (1 - y)) (-4) x := by
        have h := ((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul (4 : ℝ)
        refine h.congr_deriv ?_
        ring
      have hterm1 := h1.mul (hderiv_iter (k + 2))
      have hterm2 := (hderiv_iter (k + 1)).const_mul (4 * (k : ℝ) + 2)
      have hLHS := hterm1.sub hterm2
      have hRHS := hderiv_iter k
      have heq := hLHS.unique (hRHS.congr_of_eventuallyEq ih_ev)
      push_cast
      linarith

private lemma iteratedDeriv_G_zero : ∀ m : ℕ,
    iteratedDeriv (m + 1) G 0 = (theta m : ℝ) / (2 : ℝ) ^ (m + 1)
  | 0 => by
      rw [iteratedDeriv_one, deriv_G_eq (by norm_num)]
      simp [G, theta]
  | 1 => by
      have h0 := G_ode_base (x := 0) (by norm_num)
      have hG0 : iteratedDeriv 0 G 0 = 1 := by simp [G]
      have hG1 : iteratedDeriv 1 G 0 = 1 / 2 := by
        rw [iteratedDeriv_one, deriv_G_eq (by norm_num)]
        simp [G]
      rw [hG0, hG1] at h0
      simp only [theta]
      norm_num at h0 ⊢
      linarith
  | m + 2 => by
      have hode := G_ode_iterated (m + 1) 0 (by norm_num)
      have ih1 := iteratedDeriv_G_zero (m + 1)
      have ih0 := iteratedDeriv_G_zero m
      rw [ih1, ih0] at hode
      simp only [theta]
      have hpow : (2 : ℝ) ^ (m + 3) = 4 * (2 : ℝ) ^ (m + 1) := by ring
      have hpow2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
      have h2ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      rw [hpow]
      rw [hpow2] at hode
      push_cast at hode ⊢
      field_simp [h2ne] at hode ⊢
      linarith

lemma gCoeff_eq (n : ℕ) (hn : 0 < n) :
    gCoeff n = (((theta (n - 1) : ℚ) / ((2 ^ n * n.factorial : ℕ) : ℚ) : ℚ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold gCoeff
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one, iteratedDeriv_G_zero m]
  push_cast
  ring

end GeneratingFunction

/-! ### Part 2: The trigonometric integrals `scaledIntegral n` -/

section TrigonometricIntegrals

open OMA.S_oeis_a143991

/-- Unnormalized integral `K n = ∫ x, cos x / (1 + x^2)^n`. -/
noncomputable def K (n : ℕ) : ℝ :=
  ∫ x : ℝ, Real.cos x / (1 + x ^ 2) ^ n

/-- Auxiliary integral `S n = ∫ x, x * sin x / (1 + x^2)^n`. -/
noncomputable def S (n : ℕ) : ℝ :=
  ∫ x : ℝ, x * Real.sin x / (1 + x ^ 2) ^ n

private lemma one_le_one_add_sq (x : ℝ) : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]

private lemma pos_one_add_sq (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma integrable_cos_div_pow (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun x : ℝ => Real.cos x / (1 + x ^ 2) ^ n) := by
  have hcont : Continuous (fun x : ℝ => Real.cos x / (1 + x ^ 2) ^ n) :=
    Real.continuous_cos.div (by fun_prop) (fun x => (pow_pos (pos_one_add_sq x) n).ne')
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 : 1 ≤ 1 + x ^ 2 := one_le_one_add_sq x
  have hpow : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ n := by
    simpa using pow_le_pow_right₀ h1 hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (pos_one_add_sq x) n)]
  calc |Real.cos x| / (1 + x ^ 2) ^ n
      ≤ 1 / (1 + x ^ 2) ^ n := by
        gcongr
        exact Real.abs_cos_le_one x
    _ ≤ 1 / (1 + x ^ 2) := by
        gcongr
    _ = (1 + x ^ 2)⁻¹ := one_div _

private lemma integrable_sin_div_pow (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun x : ℝ => Real.sin x / (1 + x ^ 2) ^ n) := by
  have hcont : Continuous (fun x : ℝ => Real.sin x / (1 + x ^ 2) ^ n) :=
    Real.continuous_sin.div (by fun_prop) (fun x => (pow_pos (pos_one_add_sq x) n).ne')
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 : 1 ≤ 1 + x ^ 2 := one_le_one_add_sq x
  have hpow : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ n := by
    simpa using pow_le_pow_right₀ h1 hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (pos_one_add_sq x) n)]
  calc |Real.sin x| / (1 + x ^ 2) ^ n
      ≤ 1 / (1 + x ^ 2) ^ n := by
        gcongr
        exact Real.abs_sin_le_one x
    _ ≤ 1 / (1 + x ^ 2) := by
        gcongr
    _ = (1 + x ^ 2)⁻¹ := one_div _

private lemma integrable_x_mul_sin_div_pow (n : ℕ) (hn : 2 ≤ n) :
    Integrable (fun x : ℝ => x * Real.sin x / (1 + x ^ 2) ^ n) := by
  have hcont : Continuous (fun x : ℝ => x * Real.sin x / (1 + x ^ 2) ^ n) :=
    (continuous_id.mul Real.continuous_sin).div (by fun_prop)
      (fun x => (pow_pos (pos_one_add_sq x) n).ne')
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 : 1 ≤ 1 + x ^ 2 := one_le_one_add_sq x
  have hpow : (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ n := pow_le_pow_right₀ h1 hn
  have hax : |x| ≤ 1 + x ^ 2 := by
    cases abs_cases x with
    | inl h => nlinarith [sq_nonneg (x - 1)]
    | inr h => nlinarith [sq_nonneg (x + 1)]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos (pos_one_add_sq x) n)]
  calc |x| * |Real.sin x| / (1 + x ^ 2) ^ n
      ≤ |x| * 1 / (1 + x ^ 2) ^ 2 := by
        gcongr
        exact Real.abs_sin_le_one x
    _ = |x| / ((1 + x ^ 2) * (1 + x ^ 2)) := by ring
    _ ≤ (1 + x ^ 2) / ((1 + x ^ 2) * (1 + x ^ 2)) := by gcongr
    _ = (1 + x ^ 2)⁻¹ := by
        have hne : (1 + x ^ 2 : ℝ) ≠ 0 := (pos_one_add_sq x).ne'
        field_simp [hne]

private lemma integrable_x_mul_cos_div_pow (n : ℕ) (hn : 2 ≤ n) :
    Integrable (fun x : ℝ => x * Real.cos x / (1 + x ^ 2) ^ n) := by
  have hcont : Continuous (fun x : ℝ => x * Real.cos x / (1 + x ^ 2) ^ n) :=
    (continuous_id.mul Real.continuous_cos).div (by fun_prop)
      (fun x => (pow_pos (pos_one_add_sq x) n).ne')
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 : 1 ≤ 1 + x ^ 2 := one_le_one_add_sq x
  have hpow : (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ n := pow_le_pow_right₀ h1 hn
  have hax : |x| ≤ 1 + x ^ 2 := by
    cases abs_cases x with
    | inl h => nlinarith [sq_nonneg (x - 1)]
    | inr h => nlinarith [sq_nonneg (x + 1)]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos (pos_one_add_sq x) n)]
  calc |x| * |Real.cos x| / (1 + x ^ 2) ^ n
      ≤ |x| * 1 / (1 + x ^ 2) ^ 2 := by
        gcongr
        exact Real.abs_cos_le_one x
    _ = |x| / ((1 + x ^ 2) * (1 + x ^ 2)) := by ring
    _ ≤ (1 + x ^ 2) / ((1 + x ^ 2) * (1 + x ^ 2)) := by gcongr
    _ = (1 + x ^ 2)⁻¹ := by
        have hne : (1 + x ^ 2 : ℝ) ≠ 0 := (pos_one_add_sq x).ne'
        field_simp [hne]

private lemma integrable_inv_one_add_sq_comp (c : ℝ) (hc : c ≠ 0) :
    Integrable (fun x : ℝ => (1 + (c * x) ^ 2)⁻¹) :=
  integrable_inv_one_add_sq.comp_mul_left' hc

private lemma tendsto_cexp_neg_re_atTop {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun x : ℝ => Complex.exp (-a * (x : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ x : ℝ, ‖Complex.exp (-a * (x : ℂ))‖ = Real.exp (-a.re * x) := by
    intro x
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  simp_rw [hnorm]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)

private lemma tendsto_x_mul_cexp_neg_re_atTop {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun x : ℝ => (x : ℂ) * Complex.exp (-a * (x : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ x : ℝ, ‖(x : ℂ) * Complex.exp (-a * (x : ℂ))‖ = |x| * Real.exp (-a.re * x) := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re]
  simp_rw [hnorm]
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-a.re * x)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp := h0.comp (Tendsto.const_mul_atTop ha tendsto_id)
    have hscaled := hcomp.const_mul (a.re⁻¹)
    simp only [mul_zero] at hscaled
    refine hscaled.congr' (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, id_eq, pow_one]
    have hne : a.re ≠ 0 := ha.ne'
    have harg : -(a.re * x) = -a.re * x := by ring
    rw [harg]
    field_simp [hne]
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [abs_of_nonneg hx]

private lemma tendsto_cexp_pos_re_atBot {b : ℂ} (hb : 0 < b.re) :
    Tendsto (fun x : ℝ => Complex.exp (b * (x : ℂ))) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ x : ℝ, ‖Complex.exp (b * (x : ℂ))‖ = Real.exp (b.re * x) := by
    intro x
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  simp_rw [hnorm]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hb tendsto_id)

private lemma tendsto_x_mul_cexp_pos_re_atBot {b : ℂ} (hb : 0 < b.re) :
    Tendsto (fun x : ℝ => (x : ℂ) * Complex.exp (b * (x : ℂ))) atBot (𝓝 0) := by
  have htop := tendsto_x_mul_cexp_neg_re_atTop hb
  have hcomp := htop.comp tendsto_neg_atBot_atTop
  have hneg := hcomp.neg
  simp only [neg_zero] at hneg
  refine hneg.congr' (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]

private lemma integrable_exp_neg_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · have h : IntegrableOn (fun x : ℝ => Real.exp (1 * x)) (Set.Iic 0) :=
      integrableOn_exp_mul_Iic (by norm_num) 0
    refine h.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [Set.mem_Iic] at hx
    simp [abs_of_nonpos hx]
  · have h : IntegrableOn (fun x : ℝ => Real.exp ((-1) * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hx
    simp [abs_of_pos hx]

private lemma integrable_abs_mul_exp_neg_abs :
    Integrable (fun x : ℝ => |x| * Real.exp (-|x|)) := by
  have hhalf : Integrable (fun x : ℝ => Real.exp (-|x| / 2)) := by
    have h := integrable_exp_neg_abs.comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    ring
  refine (hhalf.const_mul 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : |x| / 2 ≤ Real.exp (|x| / 2) := by
    have := Real.add_one_le_exp (|x| / 2)
    linarith
  have h2 : |x| ≤ 2 * Real.exp (|x| / 2) := by linarith
  calc |x| * Real.exp (-|x|)
      ≤ 2 * Real.exp (|x| / 2) * Real.exp (-|x|) := by
        gcongr
    _ = 2 * Real.exp (-|x| / 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma fourier_exp_neg_abs (v : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp (-((|x| : ℝ) : ℂ))) v =
      ((2 / (1 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  set f : ℝ → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ)) *
    Complex.exp (-((|x| : ℝ) : ℂ))
  have hf_eq : (fun x : ℝ => Real.fourierChar (-inner ℝ x v) •
      Complex.exp (-((|x| : ℝ) : ℂ))) = f := by
    ext x
    simp only [f, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [hf_eq]
  have hf_int : Integrable f := by
    refine integrable_exp_neg_abs.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    simp only [f, norm_mul, Complex.norm_exp]
    have hre1 : (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (v : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    have hre2 : (-((|x| : ℝ) : ℂ)).re = -|x| := by simp
    rw [hre1, hre2, Real.exp_zero, one_mul]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn]
  set a : ℂ := 1 + 2 * Real.pi * Complex.I * (v : ℂ)
  set b : ℂ := 1 - 2 * Real.pi * Complex.I * (v : ℂ)
  have ha_re : a.re = 1 := by simp [a, Complex.mul_re, Complex.mul_im]
  have hb_re : b.re = 1 := by simp [b, Complex.mul_re, Complex.mul_im]
  have ha_ne : a ≠ 0 := by intro h; rw [h] at ha_re; simp at ha_re
  have hb_ne : b ≠ 0 := by intro h; rw [h] at hb_re; simp at hb_re
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), f x = a⁻¹ := by
    have hcongr : Set.EqOn f (fun x : ℝ => Complex.exp (-a * (x : ℂ))) (Set.Ioi 0) := by
      intro x hx
      rw [Set.mem_Ioi] at hx
      simp only [f, ← Complex.exp_add, abs_of_pos hx]
      congr 1
      simp only [a]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun y : ℝ => -a⁻¹ * Complex.exp (-a * (y : ℂ)))
          (Complex.exp (-a * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => -a * (y : ℂ)) (-a) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-a)
      refine (h1.cexp.const_mul (-a⁻¹)).congr_deriv ?_
      field_simp [ha_ne]
    have hint : IntegrableOn (fun x : ℝ => Complex.exp (-a * (x : ℂ))) (Set.Ioi 0) :=
      hf_int.integrableOn.congr_fun hcongr measurableSet_Ioi
    have htend : Tendsto (fun y : ℝ => -a⁻¹ * Complex.exp (-a * (y : ℂ))) atTop (𝓝 0) := by
      simpa using (tendsto_cexp_neg_re_atTop (by rw [ha_re]; norm_num)).const_mul (-a⁻¹)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp
  have hIic : ∫ x in Set.Iic (0 : ℝ), f x = b⁻¹ := by
    have hcongr : Set.EqOn f (fun x : ℝ => Complex.exp (b * (x : ℂ))) (Set.Iic 0) := by
      intro x hx
      rw [Set.mem_Iic] at hx
      simp only [f, ← Complex.exp_add, abs_of_nonpos hx, Complex.ofReal_neg, neg_neg]
      congr 1
      simp only [b]
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr]
    have hderiv : ∀ x ∈ Set.Iic (0 : ℝ),
        HasDerivAt (fun y : ℝ => b⁻¹ * Complex.exp (b * (y : ℂ)))
          (Complex.exp (b * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => b * (y : ℂ)) b x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul b
      refine (h1.cexp.const_mul b⁻¹).congr_deriv ?_
      field_simp [hb_ne]
    have hint : IntegrableOn (fun x : ℝ => Complex.exp (b * (x : ℂ))) (Set.Iic 0) :=
      hf_int.integrableOn.congr_fun hcongr measurableSet_Iic
    have htend : Tendsto (fun y : ℝ => b⁻¹ * Complex.exp (b * (y : ℂ))) atBot (𝓝 0) := by
      simpa using (tendsto_cexp_pos_re_atBot (by rw [hb_re]; norm_num)).const_mul b⁻¹
    rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp
  rw [hIic, hIoi]
  push_cast
  have hab : a * b = 1 + (2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2 := by
    simp only [a, b]
    ring_nf
    simp [Complex.I_sq]
  have hadd : a + b = 2 := by simp only [a, b]; ring
  rw [← hab, ← hadd]
  field_simp [ha_ne, hb_ne]

private lemma K_one : K 1 = Real.pi / Real.exp 1 := by
  set g : ℝ → ℂ := fun x => Complex.exp (-((|x| : ℝ) : ℂ))
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g := by
    refine integrable_exp_neg_abs.mono' hg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simp [g, Complex.norm_exp]
  have hfg_eq : 𝓕 g = fun v : ℝ => ((2 / (1 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ) := by
    ext v; exact fourier_exp_neg_abs v
  have hfg_int : Integrable (𝓕 g) := by
    rw [hfg_eq]
    have hreal : Integrable (fun v : ℝ => 2 / (1 + (2 * Real.pi * v) ^ 2)) := by
      simpa [div_eq_mul_inv] using
        (integrable_inv_one_add_sq_comp (2 * Real.pi) (by positivity)).const_mul 2
    exact hreal.ofReal
  have hinv := hg_int.fourierInv_fourier_eq hfg_int (v := (1 : ℝ)) hg_cont.continuousAt
  rw [Real.fourierInv_eq, hfg_eq] at hinv
  have hsub :
      (∫ v : ℝ, Real.fourierChar (inner ℝ v (1 : ℝ)) •
        ((2 / (1 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) =
      ((1 / Real.pi : ℝ) : ℂ) * ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ)) /
        ((1 + u ^ 2 : ℝ) : ℂ) := by
    set h : ℝ → ℂ := fun u => Complex.exp (Complex.I * (u : ℂ)) * ((2 / (1 + u ^ 2) : ℝ) : ℂ)
    have hcomp := Measure.integral_comp_mul_left h (2 * Real.pi)
    have hlhs :
        (fun v : ℝ => Real.fourierChar (inner ℝ v (1 : ℝ)) •
          ((2 / (1 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) =
        (fun v : ℝ => h (2 * Real.pi * v)) := by
      ext v
      simp only [h, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
        one_mul]
      congr 2
      push_cast
      ring
    rw [hlhs, hcomp, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    simp only [h, Complex.real_smul]
    have h2 : (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) * ((2 / (1 + u ^ 2) : ℝ) : ℂ)) =
        fun u : ℝ => (2 : ℂ) * (Complex.exp (Complex.I * (u : ℂ)) / ((1 + u ^ 2 : ℝ) : ℂ)) := by
      ext u
      push_cast
      ring
    rw [h2, integral_const_mul]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [hsub] at hinv
  have hre := congrArg Complex.re hinv
  have hint_c : Integrable (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) / ((1 + u ^ 2 : ℝ) : ℂ)) := by
    have hcont : Continuous (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) / ((1 + u ^ 2 : ℝ) : ℂ)) :=
      (by fun_prop : Continuous fun u : ℝ => Complex.exp (Complex.I * (u : ℂ))).div (by fun_prop)
        (fun u => Complex.ofReal_ne_zero.mpr (pos_one_add_sq u).ne')
    refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pos_one_add_sq u)]
    have hre0 : (Complex.I * (u : ℂ)).re = 0 := by simp
    rw [hre0, Real.exp_zero, one_div]
  have hre_int :
      (∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ)) / ((1 + u ^ 2 : ℝ) : ℂ)).re = K 1 := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    unfold K
    congr 1
    ext u
    simp only [Complex.reCLM_apply, pow_one, Complex.div_ofReal_re, mul_comm Complex.I,
      Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]
  simp only [g, abs_one, Complex.ofReal_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hre_int] at hre
  have hg1 : (Complex.exp (-1)).re = Real.exp (-1) := by
    rw [Complex.exp_re]
    simp
  rw [hg1, Real.exp_neg] at hre
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hre ⊢
  linarith

private lemma fourier_one_add_abs_exp_neg_abs (v : ℝ) :
    𝓕 (fun x : ℝ => (1 + ((|x| : ℝ) : ℂ)) * Complex.exp (-((|x| : ℝ) : ℂ))) v =
      ((4 / (1 + (2 * Real.pi * v) ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  set f : ℝ → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ)) *
    ((1 + ((|x| : ℝ) : ℂ)) * Complex.exp (-((|x| : ℝ) : ℂ)))
  have hf_eq : (fun x : ℝ => Real.fourierChar (-inner ℝ x v) •
      ((1 + ((|x| : ℝ) : ℂ)) * Complex.exp (-((|x| : ℝ) : ℂ)))) = f := by
    ext x
    simp only [f, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [hf_eq]
  have hf_int : Integrable f := by
    refine (integrable_exp_neg_abs.add integrable_abs_mul_exp_neg_abs).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [f, norm_mul, Complex.norm_exp, Pi.add_apply]
    have hre1 : (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (v : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    have hre2 : (-((|x| : ℝ) : ℂ)).re = -|x| := by simp
    have hnorm1 : ‖(1 : ℂ) + ((|x| : ℝ) : ℂ)‖ = 1 + |x| := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [hre1, hre2, hnorm1, Real.exp_zero, one_mul]
    linarith
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn]
  set a : ℂ := 1 + 2 * Real.pi * Complex.I * (v : ℂ)
  set b : ℂ := 1 - 2 * Real.pi * Complex.I * (v : ℂ)
  have ha_re : a.re = 1 := by simp [a, Complex.mul_re, Complex.mul_im]
  have hb_re : b.re = 1 := by simp [b, Complex.mul_re, Complex.mul_im]
  have ha_ne : a ≠ 0 := by intro h; rw [h] at ha_re; simp at ha_re
  have hb_ne : b ≠ 0 := by intro h; rw [h] at hb_re; simp at hb_re
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), f x = a⁻¹ + a⁻¹ ^ 2 := by
    have hcongr : Set.EqOn f (fun x : ℝ => (1 + (x : ℂ)) * Complex.exp (-a * (x : ℂ))) (Set.Ioi 0) := by
      intro x hx
      rw [Set.mem_Ioi] at hx
      simp only [f, abs_of_pos hx]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [a]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    set F : ℝ → ℂ := fun y => -(a⁻¹ + a⁻¹ ^ 2 + a⁻¹ * (y : ℂ)) * Complex.exp (-a * (y : ℂ))
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt F ((1 + (x : ℂ)) * Complex.exp (-a * (x : ℂ))) x := by
      intro x _
      have hlin : HasDerivAt (fun y : ℝ => a⁻¹ * (y : ℂ)) a⁻¹ x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a⁻¹
      have h1 : HasDerivAt (fun y : ℝ => -(a⁻¹ + a⁻¹ ^ 2 + a⁻¹ * (y : ℂ))) (-a⁻¹) x :=
        (hlin.const_add (a⁻¹ + a⁻¹ ^ 2)).neg
      have hlin2 : HasDerivAt (fun y : ℝ => -a * (y : ℂ)) (-a) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-a)
      have h2 := hlin2.cexp
      refine (h1.mul h2).congr_deriv ?_
      field_simp [ha_ne]
      ring
    have hint : IntegrableOn (fun x : ℝ => (1 + (x : ℂ)) * Complex.exp (-a * (x : ℂ))) (Set.Ioi 0) :=
      hf_int.integrableOn.congr_fun hcongr measurableSet_Ioi
    have htend : Tendsto F atTop (𝓝 0) := by
      have ht1 := (tendsto_cexp_neg_re_atTop (by rw [ha_re]; norm_num)).const_mul (-(a⁻¹ + a⁻¹ ^ 2))
      have ht2 := (tendsto_x_mul_cexp_neg_re_atTop (by rw [ha_re]; norm_num)).const_mul (-a⁻¹)
      have hsum := ht1.add ht2
      simp only [mul_zero, add_zero] at hsum
      refine hsum.congr (fun y => ?_)
      simp only [F]
      ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp [F]
  have hIic : ∫ x in Set.Iic (0 : ℝ), f x = b⁻¹ + b⁻¹ ^ 2 := by
    have hcongr : Set.EqOn f (fun x : ℝ => (1 - (x : ℂ)) * Complex.exp (b * (x : ℂ))) (Set.Iic 0) := by
      intro x hx
      rw [Set.mem_Iic] at hx
      simp only [f, abs_of_nonpos hx, Complex.ofReal_neg, neg_neg]
      rw [mul_left_comm, ← Complex.exp_add]
      have hexp : -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (v : ℂ) + (x : ℂ) = b * (x : ℂ) := by
        simp only [b]; ring
      rw [hexp]
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr]
    set F : ℝ → ℂ := fun y => (b⁻¹ + b⁻¹ ^ 2 - b⁻¹ * (y : ℂ)) * Complex.exp (b * (y : ℂ))
    have hderiv : ∀ x ∈ Set.Iic (0 : ℝ),
        HasDerivAt F ((1 - (x : ℂ)) * Complex.exp (b * (x : ℂ))) x := by
      intro x _
      have hlin : HasDerivAt (fun y : ℝ => b⁻¹ * (y : ℂ)) b⁻¹ x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul b⁻¹
      have h1 : HasDerivAt (fun y : ℝ => b⁻¹ + b⁻¹ ^ 2 - b⁻¹ * (y : ℂ)) (-b⁻¹) x :=
        hlin.const_sub (b⁻¹ + b⁻¹ ^ 2)
      have hlin2 : HasDerivAt (fun y : ℝ => b * (y : ℂ)) b x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul b
      have h2 := hlin2.cexp
      refine (h1.mul h2).congr_deriv ?_
      field_simp [hb_ne]
      ring
    have hint : IntegrableOn (fun x : ℝ => (1 - (x : ℂ)) * Complex.exp (b * (x : ℂ))) (Set.Iic 0) :=
      hf_int.integrableOn.congr_fun hcongr measurableSet_Iic
    have htend : Tendsto F atBot (𝓝 0) := by
      have ht1 := (tendsto_cexp_pos_re_atBot (by rw [hb_re]; norm_num)).const_mul (b⁻¹ + b⁻¹ ^ 2)
      have ht2 := (tendsto_x_mul_cexp_pos_re_atBot (by rw [hb_re]; norm_num)).const_mul (-b⁻¹)
      have hsum := ht1.add ht2
      simp only [mul_zero, add_zero] at hsum
      refine hsum.congr (fun y => ?_)
      simp only [F]
      ring
    rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp [F]
  rw [hIic, hIoi]
  push_cast
  have hab : a * b = 1 + (2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2 := by
    simp only [a, b]
    ring_nf
    simp [Complex.I_sq]
  have hnum : a * b * (a + b) + (a ^ 2 + b ^ 2) = 4 := by
    simp only [a, b]
    ring
  rw [← hab, ← hnum]
  field_simp [ha_ne, hb_ne]
  ring

private lemma K_two : K 2 = Real.pi / Real.exp 1 := by
  set g : ℝ → ℂ := fun x => (1 + ((|x| : ℝ) : ℂ)) * Complex.exp (-((|x| : ℝ) : ℂ))
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g := by
    refine (integrable_exp_neg_abs.add integrable_abs_mul_exp_neg_abs).mono'
      hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, norm_mul, Complex.norm_exp, Pi.add_apply]
    have hnorm1 : ‖(1 : ℂ) + ((|x| : ℝ) : ℂ)‖ = 1 + |x| := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have hre2 : (-((|x| : ℝ) : ℂ)).re = -|x| := by simp
    rw [hnorm1, hre2]
    linarith
  have hfg_eq : 𝓕 g = fun v : ℝ => ((4 / (1 + (2 * Real.pi * v) ^ 2) ^ 2 : ℝ) : ℂ) := by
    ext v; exact fourier_one_add_abs_exp_neg_abs v
  have hfg_int : Integrable (𝓕 g) := by
    rw [hfg_eq]
    have hcont : Continuous (fun v : ℝ => 4 / (1 + (2 * Real.pi * v) ^ 2) ^ 2) :=
      continuous_const.div (by fun_prop) (fun v => by positivity)
    have hreal : Integrable (fun v : ℝ => 4 / (1 + (2 * Real.pi * v) ^ 2) ^ 2) := by
      refine ((integrable_inv_one_add_sq_comp (2 * Real.pi) (by positivity)).const_mul 4).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_mul_inv]
      gcongr
      have h1 : 1 ≤ 1 + (2 * Real.pi * v) ^ 2 := one_le_one_add_sq _
      nlinarith
    exact hreal.ofReal
  have hinv := hg_int.fourierInv_fourier_eq hfg_int (v := (1 : ℝ)) hg_cont.continuousAt
  rw [Real.fourierInv_eq, hfg_eq] at hinv
  have hsub :
      (∫ v : ℝ, Real.fourierChar (inner ℝ v (1 : ℝ)) •
        ((4 / (1 + (2 * Real.pi * v) ^ 2) ^ 2 : ℝ) : ℂ)) =
      ((2 / Real.pi : ℝ) : ℂ) * ∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ)) /
        (((1 + u ^ 2) ^ 2 : ℝ) : ℂ) := by
    set h : ℝ → ℂ := fun u => Complex.exp (Complex.I * (u : ℂ)) * ((4 / (1 + u ^ 2) ^ 2 : ℝ) : ℂ)
    have hcomp := Measure.integral_comp_mul_left h (2 * Real.pi)
    have hlhs :
        (fun v : ℝ => Real.fourierChar (inner ℝ v (1 : ℝ)) •
          ((4 / (1 + (2 * Real.pi * v) ^ 2) ^ 2 : ℝ) : ℂ)) =
        (fun v : ℝ => h (2 * Real.pi * v)) := by
      ext v
      simp only [h, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
        one_mul]
      congr 2
      push_cast
      ring
    rw [hlhs, hcomp, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    simp only [h, Complex.real_smul]
    have h4 : (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) * ((4 / (1 + u ^ 2) ^ 2 : ℝ) : ℂ)) =
        fun u : ℝ => (4 : ℂ) * (Complex.exp (Complex.I * (u : ℂ)) / (((1 + u ^ 2) ^ 2 : ℝ) : ℂ)) := by
      ext u
      push_cast
      ring
    rw [h4, integral_const_mul]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hsub] at hinv
  have hre := congrArg Complex.re hinv
  have hint_c : Integrable (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) / (((1 + u ^ 2) ^ 2 : ℝ) : ℂ)) := by
    have hcont : Continuous (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) / (((1 + u ^ 2) ^ 2 : ℝ) : ℂ)) :=
      (by fun_prop : Continuous fun u : ℝ => Complex.exp (Complex.I * (u : ℂ))).div (by fun_prop)
        (fun u => Complex.ofReal_ne_zero.mpr (by positivity))
    refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have hre0 : (Complex.I * (u : ℂ)).re = 0 := by simp
    rw [hre0, Real.exp_zero, one_div]
    have h1 : 1 ≤ 1 + u ^ 2 := one_le_one_add_sq u
    gcongr
    nlinarith
  have hre_int :
      (∫ u : ℝ, Complex.exp (Complex.I * (u : ℂ)) / (((1 + u ^ 2) ^ 2 : ℝ) : ℂ)).re = K 2 := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    unfold K
    congr 1
    ext u
    simp only [Complex.reCLM_apply, Complex.div_ofReal_re, mul_comm Complex.I,
      Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]
  simp only [g, abs_one, Complex.ofReal_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hre_int] at hre
  have hg1 : ((1 : ℂ) + 1).re * (Complex.exp (-1)).re - ((1 : ℂ) + 1).im * (Complex.exp (-1)).im =
      2 * Real.exp (-1) := by
    simp [Complex.exp_re]
    ring
  rw [hg1, Real.exp_neg] at hre
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hre ⊢
  linarith

private lemma ibp_one (n : ℕ) (hn : 2 ≤ n) :
    2 * (n : ℝ) * K (n + 1) - (2 * (n : ℝ) - 1) * K n = S n := by
  set u : ℝ → ℝ := fun x => Real.cos x
  set u' : ℝ → ℝ := fun x => -Real.sin x
  set v : ℝ → ℝ := fun x => x / (1 + x ^ 2) ^ n
  set v' : ℝ → ℝ := fun x =>
    2 * (n : ℝ) / (1 + x ^ 2) ^ (n + 1) - (2 * (n : ℝ) - 1) / (1 + x ^ 2) ^ n
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ => Real.hasDerivAt_cos x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := by
    intro x _
    have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_add (1 : ℝ)
      refine h.congr_deriv ?_
      ring
    have hpow : HasDerivAt (fun y : ℝ => (1 + y ^ 2) ^ n)
        ((n : ℝ) * (1 + x ^ 2) ^ (n - 1) * (2 * x)) x :=
      (hasDerivAt_pow n (1 + x ^ 2)).comp x hq
    have hdiv := (hasDerivAt_id x).div hpow (by positivity)
    refine hdiv.congr_deriv ?_
    simp only [v', id_eq]
    have hne : (1 + x ^ 2 : ℝ) ≠ 0 := (pos_one_add_sq x).ne'
    have hpow_eq : (1 + x ^ 2) ^ n = (1 + x ^ 2) ^ (n - 1) * (1 + x ^ 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    have hpow_succ : (1 + x ^ 2) ^ (n + 1) = (1 + x ^ 2) ^ (n - 1) * (1 + x ^ 2) ^ 2 := by
      rw [pow_succ, hpow_eq]
      ring
    rw [hpow_succ, hpow_eq]
    field_simp [hne]
    ring
  have huv' : Integrable (u * v') := by
    have h1 := (integrable_cos_div_pow (n + 1) (by omega)).const_mul (2 * (n : ℝ))
    have h2 := (integrable_cos_div_pow n (by omega)).const_mul (2 * (n : ℝ) - 1)
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Pi.sub_apply, u, v']
    ring
  have hu'v : Integrable (u' * v) := by
    refine (integrable_x_mul_sin_div_pow n hn).neg.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Pi.neg_apply, u', v]
    ring
  have huv : Integrable (u * v) := by
    refine (integrable_x_mul_cos_div_pow n hn).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, u, v]
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hL : (∫ x : ℝ, u x * v' x) = 2 * (n : ℝ) * K (n + 1) - (2 * (n : ℝ) - 1) * K n := by
    have hfun : (fun x : ℝ => u x * v' x) =
        (fun x : ℝ => 2 * (n : ℝ) * (Real.cos x / (1 + x ^ 2) ^ (n + 1)) -
          (2 * (n : ℝ) - 1) * (Real.cos x / (1 + x ^ 2) ^ n)) := by
      ext x
      simp only [u, v']
      ring
    rw [hfun, integral_sub ((integrable_cos_div_pow (n + 1) (by omega)).const_mul _)
      ((integrable_cos_div_pow n (by omega)).const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  have hR : -∫ x : ℝ, u' x * v x = S n := by
    have hfun : (fun x : ℝ => u' x * v x) =
        fun x : ℝ => -(x * Real.sin x / (1 + x ^ 2) ^ n) := by
      ext x
      simp only [u', v]
      ring
    rw [hfun, integral_neg, neg_neg]
    rfl
  rw [hL, hR] at hibp
  exact hibp

private lemma ibp_two (n : ℕ) (hn : 2 ≤ n) :
    2 * ((n - 1 : ℕ) : ℝ) * S n = K (n - 1) := by
  have hm1 : 1 ≤ n - 1 := by omega
  have hmne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  set c : ℝ := 2 * ((n - 1 : ℕ) : ℝ)
  have hcne : c ≠ 0 := by positivity
  set u : ℝ → ℝ := fun x => Real.sin x
  set u' : ℝ → ℝ := fun x => Real.cos x
  set v : ℝ → ℝ := fun x => -(1 / (c * (1 + x ^ 2) ^ (n - 1)))
  set v' : ℝ → ℝ := fun x => x / (1 + x ^ 2) ^ n
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ => Real.hasDerivAt_sin x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := by
    intro x _
    have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_add (1 : ℝ)
      refine h.congr_deriv ?_
      ring
    have hpow : HasDerivAt (fun y : ℝ => (1 + y ^ 2) ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * (1 + x ^ 2) ^ (n - 2) * (2 * x)) x :=
      (hasDerivAt_pow (n - 1) (1 + x ^ 2)).comp x hq
    have hmul := hpow.const_mul c
    have hdiv := ((hasDerivAt_const x (1 : ℝ)).div hmul (by positivity)).neg
    refine hdiv.congr_deriv ?_
    simp only [v', c]
    have hne : (1 + x ^ 2 : ℝ) ≠ 0 := (pos_one_add_sq x).ne'
    have hpow1 : (1 + x ^ 2) ^ (n - 1) = (1 + x ^ 2) ^ (n - 2) * (1 + x ^ 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    have hpow2 : (1 + x ^ 2) ^ n = (1 + x ^ 2) ^ (n - 2) * (1 + x ^ 2) ^ 2 := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    rw [hpow1, hpow2]
    field_simp [hne, hmne]
    ring
  have huv' : Integrable (u * v') := by
    refine (integrable_x_mul_sin_div_pow n hn).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, u, v']
    ring
  have hu'v : Integrable (u' * v) := by
    refine ((integrable_cos_div_pow (n - 1) hm1).const_mul (-c⁻¹)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, u', v]
    field_simp [hcne]
  have huv : Integrable (u * v) := by
    refine ((integrable_sin_div_pow (n - 1) hm1).const_mul (-c⁻¹)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, u, v]
    field_simp [hcne]
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hL : (∫ x : ℝ, u x * v' x) = S n := by
    unfold S
    congr 1
    ext x
    simp only [u, v']
    ring
  have hR : -∫ x : ℝ, u' x * v x = c⁻¹ * K (n - 1) := by
    have hfun : (fun x : ℝ => u' x * v x) =
        fun x : ℝ => (-c⁻¹) * (Real.cos x / (1 + x ^ 2) ^ (n - 1)) := by
      ext x
      simp only [u', v]
      field_simp [hcne]
    rw [hfun, integral_const_mul]
    unfold K
    ring
  rw [hL, hR] at hibp
  have hmul : c * S n = c * (c⁻¹ * K (n - 1)) := congrArg (fun t => c * t) hibp
  rw [← mul_assoc, mul_inv_cancel₀ hcne, one_mul] at hmul
  exact hmul

private lemma K_recurrence (n : ℕ) (hn : 2 ≤ n) :
    4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * K (n + 1) =
      2 * ((n - 1 : ℕ) : ℝ) * (2 * (n : ℝ) - 1) * K n + K (n - 1) := by
  have h1 := ibp_one n hn
  have h2 := ibp_two n hn
  nlinarith

private lemma scaledIntegral_eq_aux : ∀ m : ℕ,
    scaledIntegral (m + 1) = (theta m : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ))
  | 0 => by
      unfold scaledIntegral
      change (Real.exp 1 / Real.pi) * K 1 = _
      rw [K_one]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      simp only [theta, pow_zero, Nat.factorial_zero, Nat.cast_one]
      field_simp [hpi, hexp]
  | 1 => by
      unfold scaledIntegral
      change (Real.exp 1 / Real.pi) * K 2 = _
      rw [K_two]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      simp only [theta, pow_one, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hpi, hexp]
  | m + 2 => by
      have hrec := K_recurrence (m + 2) (by omega)
      have ih1 := scaledIntegral_eq_aux (m + 1)
      have ih0 := scaledIntegral_eq_aux m
      unfold scaledIntegral at ih1 ih0 ⊢
      change (Real.exp 1 / Real.pi) * K (m + 3) = _
      change (Real.exp 1 / Real.pi) * K (m + 2) = _ at ih1
      change (Real.exp 1 / Real.pi) * K (m + 1) = _ at ih0
      have hrec' :
          4 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((Real.exp 1 / Real.pi) * K (m + 3)) =
            2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ) - 1) *
              ((Real.exp 1 / Real.pi) * K (m + 2)) +
            ((Real.exp 1 / Real.pi) * K (m + 1)) := by
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub] at hrec
        have hmul := congrArg (fun t => (Real.exp 1 / Real.pi) * t) hrec
        linarith
      rw [ih1, ih0] at hrec'
      simp only [theta]
      have hfact2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hfact1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hpow2 : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
      have hpow1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
      have hm_fact_ne : (m.factorial : ℝ) ≠ 0 := by positivity
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfact2, hpow2]
      rw [hfact1, hpow1] at hrec'
      push_cast at hrec' ⊢
      field_simp [hm_fact_ne, h2m_ne, hm1_ne, hm2_ne] at hrec' ⊢
      linarith

lemma scaledIntegral_eq (n : ℕ) (hn : 0 < n) :
    scaledIntegral n = (((theta (n - 1) : ℚ) / ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℚ) : ℚ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, scaledIntegral_eq_aux m]
  push_cast
  ring

end TrigonometricIntegrals

/-! ### Part 3: Arithmetic properties of `theta` and equality of reduced numerators -/

section Arithmetic

/-- Odd double factorial `df k = (2 * k - 1)!!` (`1, 1, 3, 15, 105, ...`). -/
def df : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * df k

lemma df_mul_two_pow_factorial : ∀ k : ℕ, 2 ^ k * k.factorial * df k = (2 * k).factorial
  | 0 => by simp [df]
  | k + 1 => by
      have ih := df_mul_two_pow_factorial k
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, df, pow_succ, Nat.factorial_succ]
      calc 2 ^ k * 2 * ((k + 1) * k.factorial) * ((2 * k + 1) * df k)
          = (2 * k + 1 + 1) * ((2 * k + 1) * (2 ^ k * k.factorial * df k)) := by ring
        _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by rw [ih]

/-- Explicit summand `besselTerm m k = (m + k).choose (2 * k) * (2 * k - 1)!!`. -/
def besselTerm (m k : ℕ) : ℕ :=
  (m + k).choose (2 * k) * df k

lemma besselTerm_mul_denom {m k : ℕ} (hk : k ≤ m) :
    2 ^ k * k.factorial * (m - k).factorial * besselTerm m k = (m + k).factorial := by
  unfold besselTerm
  have h2k : 2 * k ≤ m + k := by omega
  have hsub : m + k - 2 * k = m - k := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial h2k
  rw [hsub] at hch
  calc 2 ^ k * k.factorial * (m - k).factorial * ((m + k).choose (2 * k) * df k)
      = (m + k).choose (2 * k) * (2 ^ k * k.factorial * df k) * (m - k).factorial := by ring
    _ = (m + k).choose (2 * k) * (2 * k).factorial * (m - k).factorial := by
        rw [df_mul_two_pow_factorial]
    _ = (m + k).factorial := hch

lemma besselTerm_eq_zero_of_gt {m k : ℕ} (hk : m < k) : besselTerm m k = 0 := by
  unfold besselTerm
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma besselTerm_recurrence (m k : ℕ) :
    besselTerm (m + 2) (k + 1) = (2 * m + 3) * besselTerm (m + 1) k + besselTerm m (k + 1) := by
  by_cases hkm : k + 1 ≤ m
  · have hpos : 0 < 2 ^ (k + 1) * (k + 1).factorial * (m + 2 - (k + 1)).factorial := by
      positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    have hL := besselTerm_mul_denom (m := m + 2) (k := k + 1) (by omega)
    have hR1 := besselTerm_mul_denom (m := m + 1) (k := k) (by omega)
    have hR2 := besselTerm_mul_denom (m := m) (k := k + 1) hkm
    rw [hL]
    have hsub1 : m + 2 - (k + 1) = (m + 1 - k) := by omega
    have hsub2 : m + 2 - (k + 1) = (m - (k + 1)) + 2 := by omega
    have hfact2 : (m + 2 - (k + 1)).factorial =
        (m - k + 1) * (m - k) * (m - (k + 1)).factorial := by
      rw [hsub2, Nat.factorial_succ, Nat.factorial_succ]
      have ha : m - (k + 1) + 2 = m - k + 1 := by omega
      have hb : m - (k + 1) + 1 = m - k := by omega
      rw [ha, hb]
      ring
    have hfactL : (m + 2 + (k + 1)).factorial =
        (m + k + 3) * (m + k + 2) * (m + (k + 1)).factorial := by
      have ha : m + 2 + (k + 1) = (m + (k + 1)) + 2 := by omega
      rw [ha, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hfactR1 : (m + 1 + k).factorial = (m + (k + 1)).factorial := by
      congr 1; omega
    have hmul1 :
        2 ^ (k + 1) * (k + 1).factorial * (m + 2 - (k + 1)).factorial *
          ((2 * m + 3) * besselTerm (m + 1) k) =
        2 * (k + 1) * (2 * m + 3) * (m + (k + 1)).factorial := by
      rw [hsub1, pow_succ, Nat.factorial_succ]
      calc 2 ^ k * 2 * ((k + 1) * k.factorial) * (m + 1 - k).factorial *
            ((2 * m + 3) * besselTerm (m + 1) k)
          = 2 * (k + 1) * (2 * m + 3) *
              (2 ^ k * k.factorial * (m + 1 - k).factorial * besselTerm (m + 1) k) := by ring
        _ = 2 * (k + 1) * (2 * m + 3) * (m + 1 + k).factorial := by rw [hR1]
        _ = 2 * (k + 1) * (2 * m + 3) * (m + (k + 1)).factorial := by rw [hfactR1]
    have hmul2 :
        2 ^ (k + 1) * (k + 1).factorial * (m + 2 - (k + 1)).factorial * besselTerm m (k + 1) =
        (m - k + 1) * (m - k) * (m + (k + 1)).factorial := by
      rw [hfact2]
      calc 2 ^ (k + 1) * (k + 1).factorial * ((m - k + 1) * (m - k) * (m - (k + 1)).factorial) *
            besselTerm m (k + 1)
          = (m - k + 1) * (m - k) *
              (2 ^ (k + 1) * (k + 1).factorial * (m - (k + 1)).factorial * besselTerm m (k + 1)) := by ring
        _ = (m - k + 1) * (m - k) * (m + (k + 1)).factorial := by rw [hR2]
    rw [mul_add, hmul1, hmul2, hfactL]
    have hpoly : (m + k + 3) * (m + k + 2) = 2 * (k + 1) * (2 * m + 3) + (m - k + 1) * (m - k) := by
      zify [show k ≤ m by omega]
      ring
    rw [← add_mul, hpoly]
  · by_cases hk1 : k = m
    · subst hk1
      rw [besselTerm_eq_zero_of_gt (m := k) (k := k + 1) (by omega), add_zero]
      unfold besselTerm
      have h1 : k + 2 + (k + 1) = 2 * k + 3 := by omega
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      have h3 : k + 1 + k = 2 * k + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_self_right, Nat.choose_succ_self_right, df]
    · by_cases hk2 : k = m + 1
      · subst hk2
        rw [besselTerm_eq_zero_of_gt (m := m) (k := m + 1 + 1) (by omega), add_zero]
        unfold besselTerm
        have h1 : m + 2 + (m + 1 + 1) = 2 * (m + 2) := by omega
        have h2 : m + 1 + (m + 1) = 2 * (m + 1) := by omega
        have h3 : 2 * (m + 1 + 1) = 2 * (m + 2) := by omega
        rw [h1, h2, h3, Nat.choose_self, Nat.choose_self, one_mul, one_mul]
        have h4 : m + 1 + 1 = (m + 1) + 1 := rfl
        rw [h4, df]
        ring
      · rw [besselTerm_eq_zero_of_gt (m := m + 2) (k := k + 1) (by omega),
          besselTerm_eq_zero_of_gt (m := m + 1) (k := k) (by omega),
          besselTerm_eq_zero_of_gt (m := m) (k := k + 1) (by omega)]
        simp

lemma theta_eq_sum : ∀ m : ℕ, theta m = ∑ k ∈ Finset.range (m + 1), besselTerm m k
  | 0 => by simp [theta, besselTerm, df]
  | 1 => by
      simp [theta, Finset.sum_range_succ, besselTerm, df]
  | m + 2 => by
      rw [theta, theta_eq_sum (m + 1), theta_eq_sum m]
      rw [Finset.sum_range_succ' (fun k => besselTerm (m + 2) k) (m + 2)]
      simp_rw [besselTerm_recurrence]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 : besselTerm (m + 2) 0 = besselTerm m 0 := by simp [besselTerm]
      rw [h0]
      have htail :
          ∑ k ∈ Finset.range (m + 2), besselTerm m (k + 1) + besselTerm m 0 =
          ∑ k ∈ Finset.range (m + 1), besselTerm m k := by
        rw [Finset.sum_range_succ, besselTerm_eq_zero_of_gt (by omega), add_zero]
        rw [Finset.sum_range_succ, besselTerm_eq_zero_of_gt (by omega), add_zero]
        rw [← Finset.sum_range_succ']
      have hm2 : m + (1 + 1) = m + 2 := by omega
      rw [hm2]
      omega

lemma theta_mod_two : ∀ m : ℕ, theta m % 2 = if m % 3 = 1 then 0 else 1
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
      have ih1 := theta_mod_two (m + 1)
      have ih0 := theta_mod_two m
      simp only [theta]
      rw [Nat.add_mod, Nat.mul_mod, ih1, ih0]
      have hodd : (2 * m + 3) % 2 = 1 := by omega
      rw [hodd, one_mul]
      have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases h3 with h | h | h <;>
        simp [show (m + 1) % 3 = (m % 3 + 1) % 3 by omega,
          show (m + 2) % 3 = (m % 3 + 2) % 3 by omega, h]

lemma theta_three_mul_add_one_mod_four : ∀ k : ℕ, theta (3 * k + 1) % 4 = 2
  | 0 => by decide
  | k + 1 => by
      have ih := theta_three_mul_add_one_mod_four k
      have h1 : 3 * (k + 1) + 1 = (3 * k + 2) + 2 := by omega
      rw [h1, theta]
      have h3 : theta (3 * k + 2 + 1) =
          (2 * (3 * k + 1) + 3) * theta (3 * k + 2) + theta (3 * k + 1) := by
        have hstep : 3 * k + 2 + 1 = (3 * k + 1) + 2 := by omega
        rw [hstep, theta]
      rw [h3]
      have hexp :
          (2 * (3 * k + 2) + 3) * ((2 * (3 * k + 1) + 3) * theta (3 * k + 2) + theta (3 * k + 1)) +
            theta (3 * k + 2) =
          4 * ((9 * k ^ 2 + 18 * k + 9) * theta (3 * k + 2)) +
            (2 * (3 * k + 2) + 3) * theta (3 * k + 1) := by ring
      rw [hexp, Nat.mul_add_mod, Nat.mul_mod, ih]
      have hmod4 : (2 * (3 * k + 2) + 3) % 4 = 1 ∨ (2 * (3 * k + 2) + 3) % 4 = 3 := by omega
      rcases hmod4 with h | h <;> simp [h]

lemma not_four_dvd_theta (m : ℕ) : ¬ (4 ∣ theta m) := by
  intro hdvd
  have h0 : theta m % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  by_cases h1 : m % 3 = 1
  · have hm : m = 3 * (m / 3) + 1 := by omega
    rw [hm] at h0
    have h2 := theta_three_mul_add_one_mod_four (m / 3)
    omega
  · have h2 := theta_mod_two m
    simp [h1] at h2
    omega

private lemma div_add_div_le_div_add {a b d : ℕ} (hd : 0 < d) :
    a / d + b / d ≤ (a + b) / d := by
  have h1 : a / d * d ≤ a := Nat.div_mul_le_self a d
  have h2 : b / d * d ≤ b := Nat.div_mul_le_self b d
  have h3 : (a / d + b / d) * d ≤ a + b := by
    rw [add_mul]
    omega
  exact (Nat.le_div_iff_mul_le hd).mpr h3

private lemma div_strict_at_prime {n k p : ℕ} (hp : 0 < p) (hpn : p ∣ n)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    (n - 1 - k) / p + k / p + 1 ≤ (n - 1 + k) / p := by
  obtain ⟨q, rfl⟩ := hpn
  have hq : 1 ≤ q := by
    rcases q with _ | q
    · omega
    · omega
  have h1 : (p * q - 1 + k) / p = q + (k - 1) / p := by
    have heq : p * q - 1 + k = (k - 1) + p * q := by omega
    rw [heq, Nat.add_mul_div_left _ _ hp, add_comm]
  have h2 : (p * q - 1 - k) / p + k / p = q - 1 := by
    have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
    have hmod : k % p < p := Nat.mod_lt k hp
    have hkp : k / p < q := by
      have : p * (k / p) ≤ k := Nat.mul_div_le k p
      nlinarith
    have heq : p * q - 1 - k = (p - 1 - k % p) + p * (q - 1 - k / p) := by
      have h1' : p * (q - 1 - k / p) + p * (k / p) + p = p * q := by
        rw [← mul_add, ← mul_add_one]
        congr 1
        omega
      omega
    rw [heq, Nat.add_mul_div_left _ _ hp]
    have hsmall : (p - 1 - k % p) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hsmall, zero_add]
    omega
  rw [h1, h2]
  have hnn : 0 ≤ (k - 1) / p := Nat.zero_le _
  omega

lemma prime_dvd_besselTerm {n k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ∣ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    p ∣ besselTerm (n - 1) k := by
  have : Fact p.Prime := ⟨hp⟩
  have hprod := besselTerm_mul_denom (m := n - 1) (k := k) (by omega)
  have hne_b : besselTerm (n - 1) k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact Nat.factorial_ne_zero _ hprod.symm
  have hval_eq :
      padicValNat p (2 ^ k) + padicValNat p k.factorial +
        padicValNat p (n - 1 - k).factorial + padicValNat p (besselTerm (n - 1) k) =
      padicValNat p (n - 1 + k).factorial := by
    have h1 := congrArg (padicValNat p) hprod
    rw [padicValNat.mul (by positivity) hne_b,
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero _)] at h1
    exact h1
  have hval2 : padicValNat p (2 ^ k) = 0 := by
    rw [padicValNat.pow 2 k]
    have hndvd : ¬ (p ∣ 2) := by
      intro hd
      have := (Nat.dvd_prime Nat.prime_two).mp hd
      rcases this with h1 | h2
      · exact hp.ne_one h1
      · exact hp2 h2
    rw [padicValNat.eq_zero_of_not_dvd hndvd, mul_zero]
  set b : ℕ := Nat.log p (n - 1 + k) + 2
  have hb1 : Nat.log p (n - 1 + k) < b := by omega
  have hb2 : Nat.log p (n - 1 - k) < b :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb1
  have hb3 : Nat.log p k < b :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb1
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2, padicValNat_factorial hb3,
    hval2, zero_add] at hval_eq
  have h1mem : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hsum_le :
      (∑ i ∈ Finset.Ico 1 b, (n - 1 - k) / p ^ i) + (∑ i ∈ Finset.Ico 1 b, k / p ^ i) + 1 ≤
      ∑ i ∈ Finset.Ico 1 b, (n - 1 + k) / p ^ i := by
    rw [← Finset.sum_add_distrib]
    have hstep : ∀ i ∈ Finset.Ico 1 b, (n - 1 - k) / p ^ i + k / p ^ i ≤ (n - 1 + k) / p ^ i := by
      intro i _
      calc (n - 1 - k) / p ^ i + k / p ^ i
          ≤ ((n - 1 - k) + k) / p ^ i := div_add_div_le_div_add (pow_pos hp.pos i)
        _ ≤ (n - 1 + k) / p ^ i := Nat.div_le_div_right (by omega)
    have hstrict : (n - 1 - k) / p ^ 1 + k / p ^ 1 + 1 ≤ (n - 1 + k) / p ^ 1 := by
      simpa using div_strict_at_prime hp.pos hpn hk1 hkn
    rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h1mem]
    have herase :
        ∑ i ∈ (Finset.Ico 1 b).erase 1, ((n - 1 - k) / p ^ i + k / p ^ i) ≤
        ∑ i ∈ (Finset.Ico 1 b).erase 1, (n - 1 + k) / p ^ i :=
      Finset.sum_le_sum fun i hi => hstep i (Finset.mem_of_mem_erase hi)
    omega
  have hval_pos : 0 < padicValNat p (besselTerm (n - 1) k) := by omega
  simpa using (padicValNat_dvd_iff_le hne_b).mpr (by omega : 1 ≤ padicValNat p (besselTerm (n - 1) k))

lemma not_prime_dvd_theta {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hn : 0 < n) :
    ¬ (p ∣ theta (n - 1)) := by
  intro hdvd
  rw [theta_eq_sum] at hdvd
  have hsub : n - 1 + 1 = n := by omega
  have hsplit :
      ∑ k ∈ Finset.range (n - 1 + 1), besselTerm (n - 1) k =
      besselTerm (n - 1) 0 + ∑ k ∈ Finset.range (n - 1), besselTerm (n - 1) (k + 1) := by
    rw [Finset.sum_range_succ' (fun k => besselTerm (n - 1) k) (n - 1), add_comm]
  rw [hsplit] at hdvd
  have hsum_dvd : p ∣ ∑ k ∈ Finset.range (n - 1), besselTerm (n - 1) (k + 1) := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact prime_dvd_besselTerm hp hp2 hpn (by omega) (by omega)
  have h0_dvd : p ∣ besselTerm (n - 1) 0 := (Nat.dvd_add_left hsum_dvd).mp hdvd
  have hb0 : besselTerm (n - 1) 0 = 1 := by simp [besselTerm, df]
  rw [hb0] at h0_dvd
  exact hp.not_dvd_one h0_dvd

lemma gcd_theta_eq {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (theta (n - 1)) (2 ^ n * n.factorial) =
      Nat.gcd (theta (n - 1)) (2 ^ (n - 1) * (n - 1).factorial) := by
  set A := theta (n - 1)
  set D := 2 ^ (n - 1) * (n - 1).factorial
  have h2nD : 2 ^ n * n.factorial = 2 * n * D := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    have hfact : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      have : n - 1 + 1 = n := by omega
      rw [this]
    rw [hpow, hfact]
    simp only [D]
    ring
  rw [h2nD]
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    set g := Nat.gcd A (2 * n * D)
    have hgA : g ∣ A := Nat.gcd_dvd_left _ _
    have hgM : g ∣ 2 * n * D := Nat.gcd_dvd_right _ _
    have hnot4 : ¬ (4 ∣ g) := fun h => not_four_dvd_theta (n - 1) (dvd_trans h hgA)
    have h2D : 2 ∣ D := by
      have : 2 ^ 1 ∣ 2 ^ (n - 1) := pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_left (by simpa using this) _
    have hcop_odd : ∀ r : ℕ, r ∣ g → ¬ (2 ∣ r) → Nat.Coprime r (2 * n) := by
      intro r hrg hr2
      refine Nat.coprime_of_dvd fun p hp hpr hp2n => ?_
      have hp_ne2 : p ≠ 2 := by
        intro h
        subst h
        exact hr2 hpr
      have hpn : p ∣ n := (hp.dvd_mul.mp hp2n).resolve_left (by
        intro h2
        have := (Nat.dvd_prime Nat.prime_two).mp h2
        rcases this with h1 | h2'
        · exact hp.ne_one h1
        · exact hp_ne2 h2')
      exact not_prime_dvd_theta hp hp_ne2 hpn (by omega) (dvd_trans hpr (dvd_trans hrg hgA))
    by_cases h2g : 2 ∣ g
    · obtain ⟨r, hr⟩ := h2g
      have hr2 : ¬ (2 ∣ r) := by
        intro h
        obtain ⟨s, rfl⟩ := h
        exact hnot4 ⟨s, by rw [hr]; ring⟩
      have hcop : Nat.Coprime r (2 * n) := hcop_odd r ⟨2, by rw [hr]; ring⟩ hr2
      have hrD : r ∣ D := hcop.dvd_of_dvd_mul_left (dvd_trans ⟨2, by rw [hr]; ring⟩ hgM)
      have hcop2r : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hr2
      rw [hr]
      exact hcop2r.mul_dvd_of_dvd_of_dvd h2D hrD
    · have hcop : Nat.Coprime g (2 * n) := hcop_odd g dvd_rfl h2g
      exact hcop.dvd_of_dvd_mul_left hgM
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

lemma rat_num_div_nat (a b : ℕ) (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).num = ((a / Nat.gcd a b : ℕ) : ℤ) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
  have hg_ne : (g : ℚ) ≠ 0 := by positivity
  have ha : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb' : b = g * (b / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hbg_pos : 0 < b / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.gcd_dvd_right a b)) hg_pos
  have hcop : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  let q : ℚ := {
    num := ((a / g : ℕ) : ℤ)
    den := b / g
    den_nz := hbg_pos.ne'
    reduced := by rw [Int.natAbs_natCast]; exact hcop
  }
  have hq : (a : ℚ) / (b : ℚ) = q := by
    have hq_eq : q = ((a / g : ℕ) : ℚ) / ((b / g : ℕ) : ℚ) := by
      rw [← Rat.num_div_den q]
      simp only [q, Int.cast_natCast]
    rw [hq_eq]
    conv_lhs => rw [ha, hb']
    push_cast
    exact mul_div_mul_left _ _ hg_ne
  rw [hq]

end Arithmetic

end OMA.P_oeis_a143991

theorem OMA.solution : type_of% @OMA.S_oeis_a143991.main := by
  intro n hn
  open OMA.P_oeis_a143991 in
  refine ⟨(theta (n - 1) : ℚ) / ((2 ^ n * n.factorial : ℕ) : ℚ),
    (theta (n - 1) : ℚ) / ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℚ),
    (gCoeff_eq n hn).symm, (scaledIntegral_eq n hn).symm, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · norm_num [theta]
  · rw [rat_num_div_nat _ _ (by positivity), rat_num_div_nat _ _ (by positivity),
      gcd_theta_eq hn2]

