import OMAStatements.S_mo_365805

-- A maximum of an integral.
-- Sudharsan Rajendiran asked the original question (https://mathoverflow.net/questions/365805).
-- The central series, outer Abel coefficients and an earlier quadrature certificate come from jdnsjxhbsjdhj's public notes for mo-365805.
-- The outer and middle radius cutoffs also appear in para1lel's reduction (https://github.com/lefttosolve2/open-math-agents/pull/248590).
-- The proof here uses a Sonin energy estimate locally, Parseval and interval bounds in the middle, and a five-coefficient outer bound.
-- Coefficient proof and Lean formalization by @brennanmceachran.

namespace DiskIntegral
open AddCircle MeasureTheory ContinuousMap
open scoped Real InnerProductSpace

theorem series_energy {T : ℝ} [Fact (0 < T)] (c : ℤ → ℂ) (f : C(AddCircle T, ℂ))
    (hf : HasSum (fun n : ℤ => c n • fourier n) f) :
    HasSum (fun n : ℤ => ‖c n‖ ^ 2)
      (∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle) := by
  classical
  let F := toLp (E := ℂ) 2 haarAddCircle ℂ f
  have hL : HasSum (fun n : ℤ => c n • (fourierLp (T := T) 2 n)) F := by
    simpa [F, fourierLp] using hf.mapL (toLp (E := ℂ) 2 haarAddCircle ℂ)
  have hc (m : ℤ) : fourierCoeff F m = c m := by
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
    have hh := hL.mapL (innerSL ℂ (fourierLp (T := T) 2 m))
    simp only [innerSL_apply_apply] at hh
    rw [← hh.tsum_eq]
    rw [tsum_eq_single m]
    · simp only [innerSL_apply_apply, inner_smul_right]
      rw [(orthonormal_iff_ite.mp (orthonormal_fourier (T := T))) m m]
      simp
    · intro j hj
      simp only [innerSL_apply_apply, inner_smul_right]
      rw [(orthonormal_iff_ite.mp (orthonormal_fourier (T := T))) m j]
      simp [Ne.symm hj]
  have h := hasSum_sq_fourierCoeff F
  simp only [hc] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp haarAddCircle f (p := 2) (𝕜 := ℂ)] with x hx
  rw [show F x = f x from hx]

end DiskIntegral

namespace DiskIntegral
open Complex Real

noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

theorem phase_add (a s : ℝ) : phase (a+s) = phase a * phase s := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by simp [phase, Complex.norm_exp]

private theorem phase_re (t : ℝ) : (phase t).re = Real.cos t := by
  simp [phase, Complex.exp_re]

private theorem phase_im (t : ℝ) : (phase t).im = Real.sin t := by
  simp [phase, Complex.exp_im]

theorem polar_kernel (R s r a : ℝ) :
    let u := (r : ℂ) * phase (a+s)
    let z := (R : ℂ) * phase (-s)
    Real.sqrt (((1+r^2)*Real.cos (a+s)-2*r*R*Real.cos s)^2 +
      (1-r^2)^2 * Real.sin (a+s)^2) / (1+r^2*R^2-2*r*R*Real.cos a)^2 =
    ‖(1-2*(R*Real.cos s : ℝ)*u+u^2)/(1-z*u)^4‖ := by
  dsimp only
  let v := phase (a+s)
  have hunit : star v * v = 1 := by
    rw [Complex.star_def, Complex.conj_mul', phase_norm]
    norm_num
  have hrotate : star v * (1-2*(R*Real.cos s : ℝ)*((r : ℂ)*v)+((r : ℂ)*v)^2) =
      star v - 2*(R*Real.cos s : ℝ)*r + (r : ℂ)^2*v := by
    linear_combination (-(2 : ℂ)*(R*Real.cos s : ℝ)*r+(r : ℂ)^2*v)*hunit
  have hnum : ‖1-2*(R*Real.cos s : ℝ)*((r : ℂ)*v)+((r : ℂ)*v)^2‖ =
      Real.sqrt (((1+r^2)*Real.cos (a+s)-2*r*R*Real.cos s)^2+
        (1-r^2)^2*Real.sin (a+s)^2) := by
    have hv : ‖star v‖ = 1 := by rw [norm_star, phase_norm]
    have heq (w : ℂ) : ‖w‖ = ‖star v * w‖ := by rw [norm_mul, hv, one_mul]
    rw [heq (1-2*(R*Real.cos s : ℝ)*((r : ℂ)*v)+((r : ℂ)*v)^2), hrotate, Complex.norm_def]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat, v, phase_re, phase_im, pow_two]
    ring
  have hprod : (R : ℂ) * phase (-s) * ((r : ℂ)*v) = (R*r : ℝ)*phase a := by
    have he : phase (-s)*v = phase a := by rw [← phase_add]; congr 1 <;> ring
    push_cast
    linear_combination (R : ℂ)*r*he
  have hden : ‖1-(R*r : ℝ)*phase a‖ ^ 2 = 1+r^2*R^2-2*r*R*Real.cos a := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, phase_re, phase_im]
    nlinarith only [Real.sin_sq_add_cos_sq a, show (R*r)^2 * (Real.sin a^2+Real.cos a^2) = (R*r)^2 by rw [Real.sin_sq_add_cos_sq,mul_one]]
  rw [norm_div, norm_pow, ← hnum, hprod, ← hden]
  ring

end DiskIntegral

namespace DiskIntegral
open AddCircle ContinuousMap MeasureTheory Complex
open scoped Real

theorem angular_energy (p : ℕ → ℤ) (hp : Function.Injective p) (b : ℕ → ℂ)
    (hb : Summable (fun n => ‖b n‖)) (g : ℝ → ℂ)
    (hg : ∀ a : ℝ, HasSum (fun n => b n * Complex.exp ((p n : ℂ)*((a : ℂ)*I))) (g a)) :
    HasSum (fun n => ‖b n‖^2) ((2*Real.pi)⁻¹ * ∫ a in 0..2*Real.pi, ‖g a‖^2) := by
  classical
  let T := 2*Real.pi
  haveI : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  let terms (n : ℕ) : C(AddCircle T, ℂ) := b n • fourier (p n)
  have hterms : Summable terms := by
    apply Summable.of_norm
    simpa only [terms, norm_smul, fourier_norm, mul_one] using hb
  let f := ∑' n, terms n
  let c := Function.extend p b (fun _ => (0 : ℂ))
  have hcp (n : ℕ) : c (p n) = b n := hp.extend_apply _ _ _
  have hcz (m : ℤ) (hm : m ∉ Set.range p) : c m = 0 := Function.extend_apply' _ _ _ hm
  have hc : HasSum (fun m : ℤ => c m • fourier m) f := by
    apply (hp.hasSum_iff (fun i hi => by simp [hcz i hi])).mp
    change HasSum (fun n : ℕ => c (p n) • fourier (p n)) f
    simpa only [hcp] using hterms.hasSum
  have h := series_energy c f hc
  have h' := (hp.hasSum_iff (f := fun m => ‖c m‖^2) (fun i hi => by simp [hcz i hi])).mpr h
  have hfa (a : ℝ) : f (a : AddCircle T) = g a := by
    have he (n : ℕ) : fourier (p n) (a : AddCircle T) = Complex.exp ((p n : ℂ)*((a : ℂ)*I)) := by
      rw [fourier_coe_apply]
      congr 1
      dsimp [T]
      push_cast
      field_simp
      <;> ring
    apply HasSum.unique _ (hg a)
    simpa only [terms, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, he]
      using hterms.hasSum.mapL (ContinuousMap.evalCLM ℂ (a : AddCircle T))
  change HasSum (fun n : ℕ => ‖c (p n)‖^2) _ at h'
  simp only [hcp] at h'
  rw [AddCircle.integral_haarAddCircle] at h'
  have hi := AddCircle.intervalIntegral_preimage T 0 (fun x : AddCircle T => ‖f x‖^2)
  rw [← hi] at h'
  simpa only [zero_add, hfa, T, smul_eq_mul] using h'

end DiskIntegral

namespace DiskIntegral
open Complex

private theorem in_unit {w : ℂ} (hw : ‖w‖ < 1) : w ∈ Metric.eball 0 1 := by
  rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
  simpa using hw

theorem binomial_sum {w : ℂ} (hw : ‖w‖ < 1) (a : ℂ) :
    HasSum (fun n : ℕ => Ring.choose a n * w ^ n) ((1+w)^a) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum_sub (in_unit hw)
  simpa [binomialSeries, mul_comm] using h

theorem inv_square_sum {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => (n+1 : ℂ) * w ^ n) (1/(1-w)^2) := by
  have h := Complex.one_div_one_sub_sq_hasFPowerSeriesOnBall_zero.hasSum_sub (in_unit hw)
  simpa [FormalMultilinearSeries.ofScalars] using h

theorem square_root_norm (w : ℂ) : ‖w ^ (1/2 : ℂ)‖^2 = ‖w‖ := by
  rw [← norm_pow, ← Complex.cpow_mul_nat]
  norm_num

theorem factored_norm (a b z u : ℂ) :
    ‖((1-a*u)^(1/2 : ℂ))*((1-b*u)^(1/2 : ℂ))/(1-z*u)^2‖^2 =
    ‖((1-a*u)*(1-b*u))/(1-z*u)^4‖ := by
  simp only [norm_div, norm_mul, norm_pow, div_pow, mul_pow, square_root_norm]
  ring

end DiskIntegral

namespace DiskIntegral
open Complex Finset

noncomputable def conv (b c : ℕ → ℂ) (n : ℕ) :=
  ∑ kl ∈ antidiagonal n, b kl.1 * c kl.2

theorem conv_eval {b c : ℕ → ℂ} {z B C : ℂ}
    (hb : HasSum (fun n => b n * z^n) B) (hc : HasSum (fun n => c n * z^n) C) :
    HasSum (fun n => conv b c n * z^n) (B*C) := by
  let f := fun n => b n * z^n
  let g := fun n => c n * z^n
  have hf : Summable (fun n => ‖f n‖) := hb.summable.norm
  have hg : Summable (fun n => ‖g n‖) := hc.summable.norm
  have hs := (summable_sum_mul_antidiagonal_of_summable_norm' hf hb.summable hg hc.summable).hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg,
    show (∑' n, f n) = B from hb.tsum_eq, show (∑' n, g n) = C from hc.tsum_eq] at hs
  apply hs.congr_fun
  intro n
  rw [conv, sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k.1+k.2 = n := by simpa using hk
  rw [← hkn, pow_add]
  dsimp [f,g]
  ring

noncomputable def radicalCoef (v : ℂ) (n : ℕ) := Ring.choose (1/2 : ℂ) n * (-v)^n
noncomputable def inverseCoef (v : ℂ) (n : ℕ) := (n+1 : ℂ)*v^n
noncomputable def kernelCoef (v w z : ℂ) :=
  conv (conv (radicalCoef v) (radicalCoef w)) (inverseCoef z)

theorem radical_eval {v u : ℂ} (h : ‖v*u‖ < 1) :
    HasSum (fun n => radicalCoef v n * u^n) ((1-v*u)^(1/2 : ℂ)) := by
  have hs := binomial_sum (w := -(v*u)) (by simpa using h) (1/2)
  rw [← sub_eq_add_neg] at hs
  apply hs.congr_fun
  intro n
  simp only [radicalCoef, ← mul_assoc, ← mul_pow, neg_mul, mul_assoc]

theorem inverse_eval {v u : ℂ} (h : ‖v*u‖ < 1) :
    HasSum (fun n => inverseCoef v n * u^n) (1/(1-v*u)^2) := by
  simpa only [inverseCoef, mul_pow, mul_assoc] using inv_square_sum h

theorem kernel_eval {v w z u : ℂ} (hv : ‖v*u‖ < 1) (hw : ‖w*u‖ < 1) (hz : ‖z*u‖ < 1) :
    HasSum (fun n => kernelCoef v w z n * u^n)
      (((1-v*u)^(1/2 : ℂ))*((1-w*u)^(1/2 : ℂ))/(1-z*u)^2) := by
  simpa only [kernelCoef, div_eq_mul_inv, one_mul] using
    conv_eval (conv_eval (radical_eval hv) (radical_eval hw)) (inverse_eval hz)

end DiskIntegral

namespace DiskIntegral
open Complex

noncomputable def rootFactor (x : ℝ) : ℂ := ⟨x, Real.sqrt (1-x^2)⟩

theorem root_norm {x : ℝ} (hx : |x| ≤ 1) : ‖rootFactor x‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, mul_self_le_mul_self (abs_nonneg x) hx]
  simp only [rootFactor, ← sq, Real.sq_sqrt (sub_nonneg.mpr hsq)]
  simp

theorem root_product {x : ℝ} (hx : |x| ≤ 1) (u : ℂ) :
    (1-rootFactor x*u)*(1-star (rootFactor x)*u) = 1-2*(x : ℂ)*u+u^2 := by
  have hsum : rootFactor x + star (rootFactor x) = 2*(x : ℂ) := by
    apply Complex.ext <;> simp [Complex.star_def, rootFactor] <;> ring
  have hprod : star (rootFactor x)*rootFactor x = 1 := by
    rw [Complex.star_def, Complex.conj_mul', root_norm hx]; norm_num
  linear_combination -u*hsum + u^2*hprod

end DiskIntegral

namespace DiskIntegral
open PowerSeries Complex

noncomputable def radicalSeries (v : ℂ) : PowerSeries ℂ :=
  rescale (-v) (PowerSeries.binomialSeries ℂ (1/2 : ℂ))

theorem coeff_radical (v : ℂ) (n : ℕ) : coeff n (radicalSeries v) = radicalCoef v n := by
  simp [radicalSeries, radicalCoef, mul_comm]

theorem radical_square (v : ℂ) : radicalSeries v ^ 2 = 1 - C v * X := by
  have hb : (PowerSeries.binomialSeries ℂ (1/2 : ℂ)) ^ 2 = 1+X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    norm_num [show PowerSeries.binomialSeries ℂ (1:ℂ) = 1+X by
      simpa using (PowerSeries.binomialSeries_nat (R := ℂ) (A := ℂ) 1)]
  dsimp only [radicalSeries]
  rw [← map_pow, hb, map_add, map_one]
  simp [sub_eq_add_neg]

noncomputable def numeratorSeries (x : ℝ) : PowerSeries ℂ :=
  radicalSeries (rootFactor x)*radicalSeries (star (rootFactor x))

theorem numerator_coeff (x : ℝ) (n : ℕ) : coeff n (numeratorSeries x) =
    conv (radicalCoef (rootFactor x)) (radicalCoef (star (rootFactor x))) n := by
  simp only [numeratorSeries, PowerSeries.coeff_mul, coeff_radical, conv]

theorem numerator_square {x : ℝ} (hx : |x| ≤ 1) :
    numeratorSeries x ^ 2 = 1 - C (2*(x:ℂ))*X + X^2 := by
  have hv : rootFactor x + star (rootFactor x) = 2*(x : ℂ) := by
    apply Complex.ext <;> simp [Complex.star_def, rootFactor] <;> ring
  have hw : star (rootFactor x)*rootFactor x = 1 := by
    rw [Complex.star_def, Complex.conj_mul', root_norm hx]; norm_num
  rw [numeratorSeries, mul_pow, radical_square, radical_square]
  have h1 := congrArg (PowerSeries.C (R := ℂ)) hv
  have h2 := congrArg (PowerSeries.C (R := ℂ)) hw
  rw [map_add] at h1
  rw [map_mul, map_one] at h2
  linear_combination -X*h1 + X^2*h2

end DiskIntegral

namespace DiskIntegral
open PowerSeries

theorem numerator_differential {x : ℝ} (hx : |x| ≤ 1) :
    let B := numeratorSeries x
    let D := derivative ℂ B
    2*(D - C (2*(x:ℂ))*(X*D) + X*(X*D)) =
      2*(X*B) - C (2*(x:ℂ))*B := by
  let B := numeratorSeries x
  let D := derivative ℂ B
  change 2*(D - C (2*(x:ℂ))*(X*D) + X*(X*D)) = 2*(X*B) - C (2*(x:ℂ))*B
  have hs : B^2 = _ := numerator_square hx
  have h := congrArg (derivative ℂ) hs
  simp only [pow_two, map_add, map_sub, Derivation.leibniz, derivative_one,
    derivative_C, derivative_X, smul_eq_mul, zero_mul, mul_zero, one_mul, mul_one,
    zero_add, add_zero, zero_sub] at h
  change B*D + B*D = -C (2*(x:ℂ)) + (X+X) at h
  linear_combination B*h - 2*D*hs

theorem coefficient_recurrence {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    let f := fun k => coeff k (numeratorSeries x)
    (n+3 : ℂ)*f (n+3) = (2*n+3 : ℂ)*(x:ℂ)*f (n+2) - n*f (n+1) := by
  dsimp only
  have h := congrArg (coeff (n+2)) (numerator_differential hx)
  have h2 (a : PowerSeries ℂ) : coeff (n+2) (2*a) = 2*coeff (n+2) a := by
    simp [two_mul]
  simp only [h2, map_add, map_sub, coeff_C_mul, coeff_succ_X_mul,
    coeff_derivative, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
  linear_combination h / 2

end DiskIntegral

namespace DiskIntegral
open PowerSeries

theorem numerator_zero (x : ℝ) : coeff 0 (numeratorSeries x) = 1 := by
  rw [numerator_coeff]
  simp [conv, radicalCoef]

theorem numerator_one {x : ℝ} (hx : |x| ≤ 1) : coeff 1 (numeratorSeries x) = -(x : ℂ) := by
  have h := congrArg (coeff 0) (numerator_differential hx)
  have h2 (a : PowerSeries ℂ) : coeff 0 (2*a) = 2*coeff 0 a := by simp [two_mul]
  simp only [h2, map_add, map_sub, coeff_C_mul, coeff_zero_X_mul,
    coeff_derivative, numerator_zero, Nat.cast_zero, zero_add, mul_one, mul_zero,
    sub_zero, add_zero, zero_sub] at h
  linear_combination h / 2

theorem numerator_two {x : ℝ} (hx : |x| ≤ 1) :
    coeff 2 (numeratorSeries x) = (1-(x:ℂ)^2)/2 := by
  have h := congrArg (coeff (0+1)) (numerator_differential hx)
  have h2 (a : PowerSeries ℂ) : coeff 1 (2*a) = 2*coeff 1 a := by simp [two_mul]
  simp only [h2, map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul,
    coeff_derivative, numerator_zero, numerator_one hx, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    zero_add, mul_one, mul_zero, sub_zero, add_zero] at h
  linear_combination h / 4

end DiskIntegral

namespace DiskIntegral
open Complex OMA.S_mo_365805

noncomputable def diskCoef (R s : ℝ) := kernelCoef
  (rootFactor (R*Real.cos s)) (star (rootFactor (R*Real.cos s))) ((R : ℂ)*phase (-s))

theorem ring_energy {R r : ℝ} (s : ℝ) (hR : |R| ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ‖diskCoef R s n‖^2 * r^(2*n))
      ((2*Real.pi)⁻¹ * ∫ a in 0..2*Real.pi, A R s r a) := by
  let x := R*Real.cos s
  let v := rootFactor x
  let w := star v
  let z := (R : ℂ)*phase (-s)
  let D := (r : ℂ)*phase s
  let L (u : ℂ) := ((1-v*u)^(1/2 : ℂ))*((1-w*u)^(1/2 : ℂ))/(1-z*u)^2
  have hx : |x| ≤ 1 := by
    dsimp only [x]
    rw [abs_mul]
    simpa using mul_le_mul hR (Real.abs_cos_le_one s) (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ))
  have hv : ‖v‖ = 1 := root_norm hx
  have hw : ‖w‖ = 1 := by rw [show ‖w‖ = ‖v‖ from norm_star _, hv]
  have hz : ‖z‖ ≤ 1 := by simpa [z, norm_mul, phase_norm] using hR
  have hD : ‖D‖ = r := by simp [D, norm_mul, phase_norm, abs_of_nonneg hr]
  have hL (u : ℂ) (hu : ‖u‖ = r) :
      HasSum (fun n => diskCoef R s n * u^n) (L u) := by
    apply kernel_eval (v := v) (w := w) (z := z)
    · simpa only [norm_mul, hv, hu, one_mul] using hr1
    · simpa only [norm_mul, hw, hu, one_mul] using hr1
    · rw [norm_mul, hu]; exact (mul_le_of_le_one_left hr hz).trans_lt hr1
  let b (n : ℕ) := diskCoef R s n * D^n
  have hb : Summable (fun n => ‖b n‖) := (hL D hD).summable.norm
  have hg (a : ℝ) : HasSum (fun n : ℕ => b n * Complex.exp ((n : ℂ)*((a : ℂ)*I)))
      (L (D*phase a)) := by
    have h := hL (D*phase a) (by rw [norm_mul, hD, phase_norm, mul_one])
    apply h.congr_fun
    intro n
    simp only [b, phase, Complex.exp_nat_mul, mul_pow, mul_assoc]
  have he := angular_energy (fun n : ℕ => (n : ℤ)) Nat.cast_injective b hb
    (fun a => L (D*phase a)) (by intro a; simpa using hg a)
  have hval (a : ℝ) : ‖L (D*phase a)‖^2 = A R s r a := by
    have heq : D*phase a = (r : ℂ)*phase (a+s) := by
      rw [phase_add]; dsimp [D]; ring
    dsimp only [L]
    rw [heq, factored_norm]
    change ‖((1-rootFactor x*_)*(1-star (rootFactor x)*_))/(1-z*_)^4‖ = _
    rw [root_product hx]
    exact (polar_kernel R s r a).symm
  have hbn (n : ℕ) : ‖b n‖^2 = ‖diskCoef R s n‖^2*r^(2*n) := by
    rw [show b n = diskCoef R s n * D^n from rfl, norm_mul, norm_pow, hD, mul_pow, ← pow_mul, Nat.mul_comm n 2]
  simpa only [hval, hbn] using he

end DiskIntegral

namespace DiskIntegral

open PowerSeries Complex Finset

theorem kernel_as_sum (x : ℝ) (z : ℂ) (n : ℕ) :
    kernelCoef (rootFactor x) (star (rootFactor x)) z n =
      ∑ k ∈ range (n+1), coeff k (numeratorSeries x)*inverseCoef z (n-k) := by
  unfold kernelCoef
  rw [conv, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [numerator_coeff]

theorem numPoly0 (x : ℝ) (hx : |x| ≤ 1) : coeff 0 (numeratorSeries x) = (1)*((x:ℂ)^2)^0*((0:ℂ))^0 := by
  rw [numerator_zero]; ring

theorem numPoly1 (x : ℝ) (hx : |x| ≤ 1) : coeff 1 (numeratorSeries x) = (x:ℂ)*((-1)*((x:ℂ)^2)^0*((0:ℂ))^0) := by
  rw [numerator_one hx]; ring

theorem numPoly2 (x : ℝ) (hx : |x| ≤ 1) : coeff 2 (numeratorSeries x) = (1/2)*((x:ℂ)^2)^0*((0:ℂ))^0 + (-1/2)*((x:ℂ)^2)^1*((0:ℂ))^0 := by
  rw [numerator_two hx]; ring

theorem numPoly3 (x : ℝ) (hx : |x| ≤ 1) : coeff 3 (numeratorSeries x) = (x:ℂ)*((1/2)*((x:ℂ)^2)^0*((0:ℂ))^0 + (-1/2)*((x:ℂ)^2)^1*((0:ℂ))^0) := by
  have h := coefficient_recurrence hx 0
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [numPoly2 x hx, numPoly1 x hx] at h
  linear_combination h / 3

theorem numPoly4 (x : ℝ) (hx : |x| ≤ 1) : coeff 4 (numeratorSeries x) = (-1/8)*((x:ℂ)^2)^0*((0:ℂ))^0 + (3/4)*((x:ℂ)^2)^1*((0:ℂ))^0 + (-5/8)*((x:ℂ)^2)^2*((0:ℂ))^0 := by
  have h := coefficient_recurrence hx 1
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [numPoly3 x hx, numPoly2 x hx] at h
  linear_combination h / 4

theorem numPoly5 (x : ℝ) (hx : |x| ≤ 1) : coeff 5 (numeratorSeries x) = (x:ℂ)*((-3/8)*((x:ℂ)^2)^0*((0:ℂ))^0 + (5/4)*((x:ℂ)^2)^1*((0:ℂ))^0 + (-7/8)*((x:ℂ)^2)^2*((0:ℂ))^0) := by
  have h := coefficient_recurrence hx 2
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [numPoly4 x hx, numPoly3 x hx] at h
  linear_combination h / 5

theorem numPoly6 (x : ℝ) (hx : |x| ≤ 1) : coeff 6 (numeratorSeries x) = (1/16)*((x:ℂ)^2)^0*((0:ℂ))^0 + (-15/16)*((x:ℂ)^2)^1*((0:ℂ))^0 + (35/16)*((x:ℂ)^2)^2*((0:ℂ))^0 + (-21/16)*((x:ℂ)^2)^3*((0:ℂ))^0 := by
  have h := coefficient_recurrence hx 3
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [numPoly5 x hx, numPoly4 x hx] at h
  linear_combination h / 6

theorem numPoly7 (x : ℝ) (hx : |x| ≤ 1) : coeff 7 (numeratorSeries x) = (x:ℂ)*((5/16)*((x:ℂ)^2)^0*((0:ℂ))^0 + (-35/16)*((x:ℂ)^2)^1*((0:ℂ))^0 + (63/16)*((x:ℂ)^2)^2*((0:ℂ))^0 + (-33/16)*((x:ℂ)^2)^3*((0:ℂ))^0) := by
  have h := coefficient_recurrence hx 4
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [numPoly6 x hx, numPoly5 x hx] at h
  linear_combination h / 7

theorem numPoly8 (x : ℝ) (hx : |x| ≤ 1) : coeff 8 (numeratorSeries x) = (-5/128)*((x:ℂ)^2)^0*((0:ℂ))^0 + (35/32)*((x:ℂ)^2)^1*((0:ℂ))^0 + (-315/64)*((x:ℂ)^2)^2*((0:ℂ))^0 + (231/32)*((x:ℂ)^2)^3*((0:ℂ))^0 + (-429/128)*((x:ℂ)^2)^4*((0:ℂ))^0 := by
  have h := coefficient_recurrence hx 5
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [numPoly7 x hx, numPoly6 x hx] at h
  linear_combination h / 8

theorem numPoly9 (x : ℝ) (hx : |x| ≤ 1) : coeff 9 (numeratorSeries x) = (x:ℂ)*((-35/128)*((x:ℂ)^2)^0*((0:ℂ))^0 + (105/32)*((x:ℂ)^2)^1*((0:ℂ))^0 + (-693/64)*((x:ℂ)^2)^2*((0:ℂ))^0 + (429/32)*((x:ℂ)^2)^3*((0:ℂ))^0 + (-715/128)*((x:ℂ)^2)^4*((0:ℂ))^0) := by
  have h := coefficient_recurrence hx 6
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [numPoly8 x hx, numPoly7 x hx] at h
  linear_combination h / 9

theorem numPoly10 (x : ℝ) (hx : |x| ≤ 1) : coeff 10 (numeratorSeries x) = (7/256)*((x:ℂ)^2)^0*((0:ℂ))^0 + (-315/256)*((x:ℂ)^2)^1*((0:ℂ))^0 + (1155/128)*((x:ℂ)^2)^2*((0:ℂ))^0 + (-3003/128)*((x:ℂ)^2)^3*((0:ℂ))^0 + (6435/256)*((x:ℂ)^2)^4*((0:ℂ))^0 + (-2431/256)*((x:ℂ)^2)^5*((0:ℂ))^0 := by
  have h := coefficient_recurrence hx 7
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [numPoly9 x hx, numPoly8 x hx] at h
  linear_combination h / 10

end DiskIntegral

namespace DiskIntegral

-- Squared Taylor prefix through n = 10, with U = R² and V = cos²(s).

noncomputable def prefixTen (U V : ℝ) : ℝ :=
  U^0*(685752361/651755520) +
      U^1*((-116794047443/953518325760) + V*(-8946175153/36673781760)) +
      U^2*((-86451073/4584222720) + V*((-2391538931/158919720960) + V*(13099048955/190703665152))) +
      U^3*((-263836513/21670871040) + V*((30048077/15891972096) + V*((47060452853/190703665152) + V*(-40952257397/17027112960)))) +
      U^4*((-2464279/114605568) + V*((2804341/77395968) + V*((631863961/851355648) + V*((-115372823749/17027112960) + V*(2430340461/89030656))))) +
      U^5*((-46771/658944) + V*((38221/113696) + V*((84195143/17199104) + V*((-116814704231/2837852160) + V*((1348340176137/10594648064) + V*(-81853435429/380190720)))))) +
      U^6*((-167/2145) + V*((-4463/3328) + V*((-3524873/165376) + V*((6343786427/42997760) + V*((-241781665/3762304) + V*((-4593267285067/7223623680) + V*(1143206935343/1111326720))))))) +
      U^7*((-223/3315) + V*((1/15) + V*((7865/512) + V*((-2955953/82688) + V*((-18535673123/18522112) + V*((772778127517/277831680) + V*((-1080210830743/1111326720) + V*(-34512835929/18522112)))))))) +
      U^8*((-287/4845) + V*((1/17) + V*(V*((-7865/128) + V*((924385605/1157632) + V*((3913452257/9922560) + V*((-103275757871/13891584) + V*((148093147631/18522112) + V*(-379512991/8716288))))))))) +
      U^9*((-359/6783) + V*((1/19) + V*(V*(V*((401115/3584) + V*((-113900215/51072) + V*((8185701095/1634304) + V*((1580655791/544768) + V*((-88418469997/8716288) + V*(637906555/229376)))))))))) +
      U^10*((2080/399) + V*((1/21) + V*(V*(V*(V*((-508079/5376) + V*((25148695/10752) + V*((-117312767/14336) + V*((188069453/28672) + V*((1322743565/688128) + V*(-112285459/65536))))))))))) +
      U^11*((-121/21) + V*(1 + V*(V*(V*(V*(V*((46189/1536) + V*((-1524237/1792) + V*((59445243/16384) + V*((-231175945/49152) + V*(112285459/65536)))))))))))

private noncomputable def certRow0 (U : ℝ) : ℝ :=
  ((11859241759/4767591628800) + U*((86451073/4584222720) + U*((263836513/21670871040) + U*((2464279/114605568) + U*((46771/658944) + U*((167/2145) + U*((223/3315) + U*((287/4845) + U*((359/6783) + U*((-2080/399) + U*(121/21)))))))))))

private theorem certRow0_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow0 U := by
  have hid : certRow0 U = (2380340424133464694023132324218750000/17759922624280942365465921703770783)*U^0*(841/2500-U)^10 +
      (3319349718559533357620239257812500000/1973324736031215818385102411530087)*U^1*(841/2500-U)^9 +
      (23295774543521199375391006469726562500/2537131803468706052209417386252969)*U^2*(841/2500-U)^8 +
      (515518225882689712047576904296875000000/17759922624280942365465921703770783)*U^3*(841/2500-U)^7 +
      (150440356661811325524806976318359375000/2537131803468706052209417386252969)*U^4*(841/2500-U)^6 +
      (208654288987053593195295104980468750000/2537131803468706052209417386252969)*U^5*(841/2500-U)^5 +
      (15376213484893001188453326660156250000/195163984882208157862262875865613)*U^6*(841/2500-U)^4 +
      (917837226003700195852541918879687500000/17759922624280942365465921703770783)*U^7*(841/2500-U)^3 +
      (395935123784122343938328116235946875000/17759922624280942365465921703770783)*U^8*(841/2500-U)^2 +
      (5970105672697612481392812485874050000/1044701330840055433262701276692399)*U^9*(841/2500-U)^1 +
      (1671419987221940866270540376705909369/2537131803468706052209417386252969)*U^10*(841/2500-U)^0 := by
    unfold certRow0
    ring
  rw [hid]
  positivity

private noncomputable def certRow1 (U : ℝ) : ℝ :=
  ((29090628643/5959489536000) + U*((8825793883/433417420800) + U*((1142851811/95351832576) + U*((1065490823/59594895360) + U*((39760309/1064194560) + U*((232783/1098240) + U*((2009/33150) + U*((517/9690) + U*((3233/67830) + U*((-20819/3990) + U*(1189/210)))))))))))

private theorem certRow1_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow1 U := by
  have hid : certRow1 U = (135463795824907720088958740234375000000/515037756104147328598511729409352707)*U^0*(841/2500-U)^10 +
      (1544738169926295522600412368774414062500/515037756104147328598511729409352707)*U^1*(841/2500-U)^9 +
      (7844412928003386640921235084533691406250/515037756104147328598511729409352707)*U^2*(841/2500-U)^8 +
      (709674935923831330269575119018554687500/15607204730428706927227628163919779)*U^3*(841/2500-U)^7 +
      (2172154063824883565513658523559570312500/24525607433530825171357701400445367)*U^4*(841/2500-U)^6 +
      (8671287561822932900890002326965332031250/73576822300592475514073104201336101)*U^5*(841/2500-U)^5 +
      (2667820485355119483642822318957519531250/24525607433530825171357701400445367)*U^6*(841/2500-U)^4 +
      (11840814094971226259974615311360546875000/171679252034715776199503909803117569)*U^7*(841/2500-U)^3 +
      (874096103811502137520880931867963125000/30296338594361607564618337024079571)*U^8*(841/2500-U)^2 +
      (3709607888869242319466427651621614484500/515037756104147328598511729409352707)*U^9*(841/2500-U)^1 +
      (598591764680189872968983203087835403409/735768223005924755140731042013361010)*U^10*(841/2500-U)^0 := by
    unfold certRow1
    ring
  rw [hid]
  positivity

private noncomputable def certRow2 (U : ℝ) : ℝ :=
  ((57809606783/7945986048000) + U*((872829900779/42908324659200) + U*((2851242841/451666575360) + U*((-143551/64157184) + U*((-47066471/448081920) + U*((872336917/1064194560) + U*((-7317641/25459200) + U*((46/969) + U*((1438/33915) + U*((-3473/665) + U*(584/105)))))))))))

private theorem certRow2_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow2 U := by
  have hid : certRow2 U = (67299239783314988017082214355468750000/171679252034715776199503909803117569)*U^0*(841/2500-U)^10 +
      (19879887956800262909382581710815429687500/4635339804937325957386605564684174363)*U^1*(841/2500-U)^9 +
      (97328837903696375894360244274139404296875/4635339804937325957386605564684174363)*U^2*(841/2500-U)^8 +
      (93660999870712313152253627777099609375000/1545113268312441985795535188228058121)*U^3*(841/2500-U)^7 +
      (5820455662288697041822946071624755859375/50937800054256329202050610600924993)*U^4*(841/2500-U)^6 +
      (5125269621972812780271215896606445312500/34852178984491172611929365148001311)*U^5*(841/2500-U)^5 +
      (5263582767623980452475279853717041015625/40132812163959532098585329564365146)*U^6*(841/2500-U)^4 +
      (372550611756731550883447790181732910156250/4635339804937325957386605564684174363)*U^7*(841/2500-U)^3 +
      (151020252913443389082731767408802179531250/4635339804937325957386605564684174363)*U^8*(841/2500-U)^2 +
      (583459497774679061094726325661244148250/73576822300592475514073104201336101)*U^9*(841/2500-U)^1 +
      (648673572422431548843605097168994199183/735768223005924755140731042013361010)*U^10*(841/2500-U)^0 := by
    unfold certRow2
    ring
  rw [hid]
  positivity

private noncomputable def certRow3 (U : ℝ) : ℝ :=
  ((115247563063/11918979072000) + U*((134401827061/7151387443200) + U*((27172831913/1787846860800) + U*((9333017929/529732403200) + U*((-4495493489/340542259200) + U*((38120426423/56757043200) + U*((-145959401/214988800) + U*((915577/1653760) + U*((2519/67830) + U*((-20857/3990) + U*(1147/210)))))))))))

private theorem certRow3_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow3 U := by
  have hid : certRow3 U = (268331642874982208013534545898437500000/515037756104147328598511729409352707)*U^0*(841/2500-U)^10 +
      (779663205190519802272319793701171875000/140464842573858362345048653475278011)*U^1*(841/2500-U)^9 +
      (3161928996208203628659248352050781250000/118854866793264768138118091402158317)*U^2*(841/2500-U)^8 +
      (66713837894144396096391975879669189453125/882921867607109706168877250416033212)*U^3*(841/2500-U)^7 +
      (248740744845830305415203483104705810546875/1765843735214219412337754500832066424)*U^4*(841/2500-U)^6 +
      (636631054786777618962498318508148193359375/3531687470428438824675509001664132848)*U^5*(841/2500-U)^5 +
      (567446160311009573024575171296209716796875/3531687470428438824675509001664132848)*U^6*(841/2500-U)^4 +
      (128511788901561369541969514417928271484375/1301148015421003777512029632192048944)*U^7*(841/2500-U)^3 +
      (994070691967224930528743417115675217890625/24721812292999071772728563011648929936)*U^8*(841/2500-U)^2 +
      (121281848308617232330507416731269295949625/12360906146499535886364281505824464968)*U^9*(841/2500-U)^1 +
      (178061445323959812476846409778272931171/163504049556872167809051342669635780)*U^10*(841/2500-U)^0 := by
    unfold certRow3
    ring
  rw [hid]
  positivity

private noncomputable def certRow4 (U : ℝ) : ℝ :=
  ((287561431903/23837958144000) + U*((112416129863/7151387443200) + U*((139895578241/2383795814400) + U*((56098472147/14302774886400) + U*((1664478857297/33373141401600) + U*((-803541780473/695273779200) + U*((58736527891/14872166400) + U*((-139262579/81034240) + U*((-121811537/243102720) + U*((-10438/1995) + U*(563/105)))))))))))

private theorem certRow4_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow4 U := by
  have hid : certRow4 U = (334765566400019451975822448730468750000/515037756104147328598511729409352707)*U^0*(841/2500-U)^10 +
      (1497601760609396733343601226806640625000/220730466901777426542219312604008303)*U^1*(841/2500-U)^9 +
      (16569486811490022057667374610900878906250/515037756104147328598511729409352707)*U^2*(841/2500-U)^8 +
      (563200298032011957556287944316864013671875/6180453073249767943182140752912232484)*U^3*(841/2500-U)^7 +
      (29512485247160220267471281888484954833984375/173052686050993502409099941081542509552)*U^4*(841/2500-U)^6 +
      (487748114084984390256504785152435302734375/2218624180140942338578204372840288584)*U^5*(841/2500-U)^5 +
      (136511403710853537877705585477491290283203125/692210744203974009636399764326170038208)*U^6*(841/2500-U)^4 +
      (1501187519984142121662292444226721142578125/12360906146499535886364281505824464968)*U^7*(841/2500-U)^3 +
      (541012975203789707355220015674350341953125/10987472130221809676768250227399524416)*U^8*(841/2500-U)^2 +
      (589470994528357148376231828962025265207375/49443624585998143545457126023297859872)*U^9*(841/2500-U)^1 +
      (1720811361958992214349357725521636108869/1308032396454977342472410741357086240)*U^10*(841/2500-U)^0 := by
    unfold certRow4
    ring
  rw [hid]
  positivity

private noncomputable def certRow5 (U : ℝ) : ℝ :=
  ((1435948907/99324825600) + U*((95417470243/8581664931840) + U*((35414646329/225833287680) + U*((-162945806669/660128071680) + U*((347927495381/5005971210240) + U*((-55196374923343/20023884840960) + U*((11275942108829/910176583680) + U*((-54005163379/3500679168) + U*((2718210421/437584896) + U*((-125144323/25740288) + U*(221/42)))))))))))

private theorem certRow5_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow5 U := by
  have hid : certRow5 U = (133733163308352231979370117187500000000/171679252034715776199503909803117569)*U^0*(841/2500-U)^10 +
      (5291734508761542383581399917602539062500/662191400705332279626657937812024909)*U^1*(841/2500-U)^9 +
      (175325775363676168778911232948303222656250/4635339804937325957386605564684174363)*U^2*(841/2500-U)^8 +
      (60610618352403142998449504375457763671875/561859370295433449380194613901112044)*U^3*(841/2500-U)^7 +
      (53542158766481649295051300525665283203125/262731810806164224305313675731086806)*U^4*(841/2500-U)^6 +
      (548763441602805436455612223704738616943359375/2076632232611922028909199292978510114624)*U^5*(841/2500-U)^5 +
      (5200976030636300165753028826153045654296875/21974944260443619353536500454799048832)*U^6*(841/2500-U)^4 +
      (85590683969934601518348190347596251708984375/593323495031977722545485512279574318464)*U^7*(841/2500-U)^3 +
      (34065167696607276345438423811608820519140625/593323495031977722545485512279574318464)*U^8*(841/2500-U)^2 +
      (765473692656496309283891693043966790120625/56506999526855021194808144026626125568)*U^9*(841/2500-U)^1 +
      (27242786066784209080836407379083491922653/18835666508951673731602714675542041856)*U^10*(841/2500-U)^0 := by
    unfold certRow5
    ring
  rw [hid]
  positivity

private noncomputable def certRow6 (U : ℝ) : ℝ :=
  ((57384863351/3405422592000) + U*((71394226159/14302774886400) + U*((942942170251/2860554977280) + U*((-5956258463/5576130560) + U*((445105036301/392625192960) + U*((-59098976588279/33373141401600) + U*((931764527761/86683484160) + U*((-5046910553/243102720) + U*((124134565153/5834465280) + U*((-606157523/42900480) + U*(323767/64512)))))))))))

private theorem certRow6_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow6 U := by
  have hid : certRow6 U = (66804773350013419985771179199218750000/73576822300592475514073104201336101)*U^0*(841/2500-U)^10 +
      (14168799845629183109849691390991210937500/1545113268312441985795535188228058121)*U^1*(841/2500-U)^9 +
      (9642042816144136865623295307159423828125/220730466901777426542219312604008303)*U^2*(841/2500-U)^8 +
      (111337279837678851405851542949676513671875/882921867607109706168877250416033212)*U^3*(841/2500-U)^7 +
      (41531850684229015102665219438076019287109375/173052686050993502409099941081542509552)*U^4*(841/2500-U)^6 +
      (4393904195283434174118393274639129638671875/14126749881713755298702036006656531392)*U^5*(841/2500-U)^5 +
      (45050770918870234202955107380695892333984375/162873116283288002267388179841451773696)*U^6*(841/2500-U)^4 +
      (16491755376445383999047323928807227685546875/98887249171996287090914252046595719744)*U^7*(841/2500-U)^3 +
      (51891172556899576109849250206199271243046875/791097993375970296727314016372765757952)*U^8*(841/2500-U)^2 +
      (3031879922150485534423108244881358212273625/197774498343992574181828504093191439488)*U^9*(841/2500-U)^1 +
      (123079831443017832356383117585501022889059/75342666035806694926410858702168167424)*U^10*(841/2500-U)^0 := by
    unfold certRow6
    ring
  rw [hid]
  positivity

private noncomputable def certRow7 (U : ℝ) : ℝ :=
  ((20852743147/1083543552000) + U*((-9518103253/3575693721600) + U*((11863040309/19864965120) + U*((-4181506501157/1430277488640) + U*((1498777312139/238379581440) + U*((-1571715681/591219200) + U*((-3558512803/257986560) + U*((221189779051/6667960320) + U*((-26586398323/1111326720) + U*((-77838321/10895360) + U*(7191601/645120)))))))))))

private theorem certRow7_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow7 U := by
  have hid : certRow7 U = (48551576088648289442062377929687500000/46821614191286120781682884491759337)*U^0*(841/2500-U)^10 +
      (938086488224854692816734313964843750000/90889015783084822693855011072238713)*U^1*(841/2500-U)^9 +
      (407695306411942392587661743164062500000/8175202477843608390452567133481789)*U^2*(841/2500-U)^8 +
      (450649714531164517086766660213470458984375/3090226536624883971591070376456116242)*U^3*(841/2500-U)^7 +
      (1718315523504059786864840829372406005859375/6180453073249767943182140752912232484)*U^4*(841/2500-U)^6 +
      (184706195776946589112369622684478759765625/515037756104147328598511729409352707)*U^5*(841/2500-U)^5 +
      (7851607209968947185582827131953765869140625/24721812292999071772728563011648929936)*U^6*(841/2500-U)^4 +
      (303097622061720610116774931717731044873046875/1582195986751940593454628032745531515904)*U^7*(841/2500-U)^3 +
      (79949083217365626965887917368452323776796875/1054797324501293728969752021830354343936)*U^8*(841/2500-U)^2 +
      (113254163534410991513489676092406556290400375/6328783947007762373818512130982126063616)*U^9*(841/2500-U)^1 +
      (2904251119373895341623284665683604367264679/1506853320716133898528217174043363348480)*U^10*(841/2500-U)^0 := by
    unfold certRow7
    ring
  rw [hid]
  positivity

private noncomputable def certRow8 (U : ℝ) : ℝ :=
  ((57314072779/2648662016000) + U*((-11548009121/975189196800) + U*((5253610468609/5363540582400) + U*((-137446081705253/21454162329600) + U*((21849469327333/1021626777600) + U*((-14747630922919/510813388800) + U*((-1531997244679/65012613120) + U*((2681750813557/20003880960) + U*((-3551342849753/20003880960) + U*((7623770549/73543680) + U*(-118547677/5160960)))))))))))

private theorem certRow8_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow8 U := by
  have hid : certRow8 U = (66722362277796491980552673339843750000/57226417344905258733167969934372523)*U^0*(841/2500-U)^10 +
      (53050175649070916697382926940917968750000/4635339804937325957386605564684174363)*U^1*(841/2500-U)^9 +
      (261933280259418577916920185089111328125000/4635339804937325957386605564684174363)*U^2*(841/2500-U)^8 +
      (19093536121063375688533484935760498046875/114452834689810517466335939868745046)*U^3*(841/2500-U)^7 +
      (1678353175335546730268613193035125732421875/5297531205642658237013263502496199272)*U^4*(841/2500-U)^6 +
      (4313407581659718607108464421627044677734375/10595062411285316474026527004992398544)*U^5*(841/2500-U)^5 +
      (2105470558303247746158132390156951904296875/5816897010117428652406720708623277632)*U^6*(841/2500-U)^4 +
      (1047589193474969565609624121199337519189453125/4746587960255821780363884098236594547712)*U^7*(841/2500-U)^3 +
      (1676708403914251012782113972865722998845546875/18986351841023287121455536392946378190848)*U^8*(841/2500-U)^2 +
      (66238795333998580373067197294704759004274125/3164391973503881186909256065491063031808)*U^9*(841/2500-U)^1 +
      (345658711038620564480136690909346252009939/154549058534988092156740222978806497280)*U^10*(841/2500-U)^0 := by
    unfold certRow8
    ring
  rw [hid]
  positivity

private noncomputable def certRow9 (U : ℝ) : ℝ :=
  ((143223240197/5959489536000) + U*((-107500312043/4767591628800) + U*((3567682222411/2383795814400) + U*((-29178737380523/2383795814400) + U*((757863992023/13544294400) + U*((-7412145737011/52973240320) + U*((1229825207297/7223623680) + U*((-15704911657/317521920) + U*((-13942151743/185221120) + U*((2494690691/43581440) + U*(-8388453/1146880)))))))))))

private theorem certRow9_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow9 U := by
  have hid : certRow9 U = (666935184025205671787261962890625000000/515037756104147328598511729409352707)*U^0*(841/2500-U)^10 +
      (6458854865077503491193056106567382812500/515037756104147328598511729409352707)*U^1*(841/2500-U)^9 +
      (32817723312964180001989006996154785156250/515037756104147328598511729409352707)*U^2*(841/2500-U)^8 +
      (5886294643187776693029701709747314453125/31214409460857413854455256327839558)*U^3*(841/2500-U)^7 +
      (366687536034961948462799565792083740234375/1030075512208294657197023458818705414)*U^4*(841/2500-U)^6 +
      (443817178316664545963983738956451416015625/969482835019571442067786784770546272)*U^5*(841/2500-U)^5 +
      (1503528937974884373037834940670745849609375/3662490710073936558922750075799841472)*U^6*(841/2500-U)^4 +
      (133230823584779291416895964301586667431640625/527398662250646864484876010915177171968)*U^7*(841/2500-U)^3 +
      (26733222964390204259540824366125393898984375/263699331125323432242438005457588585984)*U^8*(841/2500-U)^2 +
      (28817775415154718102361480516413692309743375/1205482656572907118822573739234690678784)*U^9*(841/2500-U)^1 +
      (30470120802517455839688381501441295378442071/12054826565729071188225737392346906787840)*U^10*(841/2500-U)^0 := by
    unfold certRow9
    ring
  rw [hid]
  positivity

private noncomputable def certRow10 (U : ℝ) : ℝ :=
  ((7411285489/280446566400) + U*((-170072759/4889837568) + U*((2067830071919/953518325760) + U*((-1127211251307/52973240320) + U*((59133449447689/476759162880) + U*((-72047735254111/158919720960) + U*((2218665592369/2063892480) + U*((-71865524669/43581440) + U*((698389749713/444530688) + U*((-7277033835/8716288) + U*(85771227/458752)))))))))))

private theorem certRow10_nonneg (U : ℝ) (hU : 0 ≤ U) (hH : 0 ≤ 841/2500-U) :
    0 ≤ certRow10 U := by
  have hid : certRow10 U = (43139359267661347985267639160156250000/30296338594361607564618337024079571)*U^0*(841/2500-U)^10 +
      (7008996145483048167079687118530273437500/515037756104147328598511729409352707)*U^1*(841/2500-U)^9 +
      (36889823723717498308978974819183349609375/515037756104147328598511729409352707)*U^2*(841/2500-U)^8 +
      (30948297370539075471542775630950927734375/147153644601184951028146208402672202)*U^3*(841/2500-U)^7 +
      (1633167607277077573090131628513336181640625/4120302048833178628788093835274821656)*U^4*(841/2500-U)^6 +
      (8431397771958904171279259797420501708984375/16481208195332714515152375341099286624)*U^5*(841/2500-U)^5 +
      (4323745969377377155372306137108062744140625/9417833254475836865801357337771020928)*U^6*(841/2500-U)^4 +
      (713024661444815337623040364373053759765625/2523438575361946720023330195766397952)*U^7*(841/2500-U)^3 +
      (21872291015162035654248025398332244510546875/191781331727507950721773094878246244352)*U^8*(841/2500-U)^2 +
      (20910194042218546171885204615628519976115625/767125326910031802887092379512984977408)*U^9*(841/2500-U)^1 +
      (1285800942559900808034233845010844326493551/438357329662875315935481359721705701376)*U^10*(841/2500-U)^0 := by
    unfold certRow10
    ring
  rw [hid]
  positivity

set_option maxHeartbeats 4000000 in
theorem prefix_ten_bound (U V : ℝ) (hU : 0 ≤ U) (hH : U ≤ 841/2500)
    (hV : 0 ≤ V) (hV1 : V ≤ 1) :
    prefixTen U V ≤ (685752361/651755520) - (3/25 + 11/50*V)*U := by
  have hHU : 0 ≤ 841/2500-U := sub_nonneg.mpr hH
  have hVV : 0 ≤ 1-V := sub_nonneg.mpr hV1
  have hid : (685752361/651755520) - (3/25 + 11/50*V)*U - prefixTen U V =
    U*(1*certRow0 U*V^0*(1-V)^10 +
      10*certRow1 U*V^1*(1-V)^9 +
      45*certRow2 U*V^2*(1-V)^8 +
      120*certRow3 U*V^3*(1-V)^7 +
      210*certRow4 U*V^4*(1-V)^6 +
      252*certRow5 U*V^5*(1-V)^5 +
      210*certRow6 U*V^6*(1-V)^4 +
      120*certRow7 U*V^7*(1-V)^3 +
      45*certRow8 U*V^8*(1-V)^2 +
      10*certRow9 U*V^9*(1-V)^1 +
      1*certRow10 U*V^10*(1-V)^0) := by
    unfold prefixTen certRow0 certRow1 certRow2 certRow3 certRow4 certRow5 certRow6 certRow7 certRow8 certRow9 certRow10
    ring
  have hr0 := certRow0_nonneg U hU hHU
  have hr1 := certRow1_nonneg U hU hHU
  have hr2 := certRow2_nonneg U hU hHU
  have hr3 := certRow3_nonneg U hU hHU
  have hr4 := certRow4_nonneg U hU hHU
  have hr5 := certRow5_nonneg U hU hHU
  have hr6 := certRow6_nonneg U hU hHU
  have hr7 := certRow7_nonneg U hU hHU
  have hr8 := certRow8_nonneg U hU hHU
  have hr9 := certRow9_nonneg U hU hHU
  have hr10 := certRow10_nonneg U hU hHU
  apply sub_nonneg.mp
  rw [hid]
  positivity

end DiskIntegral

namespace DiskIntegral

open PowerSeries Complex Finset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower0 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^0 = ⟨(1)*(x)^0*(y)^0,0⟩ := by
  apply Complex.ext <;> norm_num

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal0 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 0 (numeratorSeries x) = (((1)*(x^2)^0*((0:ℝ))^0 : ℝ) : ℂ) := by
  rw [numPoly0 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower1 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^1 = ⟨(1)*(x)^1*(y)^0,(1)*(x)^0*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 0, zPower0]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal1 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 1 (numeratorSeries x) = ((x*((-1)*(x^2)^0*((0:ℝ))^0) : ℝ) : ℂ) := by
  rw [numPoly1 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower2 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^2 = ⟨(-1)*(x)^0*(y)^2 + (1)*(x)^2*(y)^0,(2)*(x)^1*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 1, zPower1]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal2 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 2 (numeratorSeries x) = (((1/2)*(x^2)^0*((0:ℝ))^0 + (-1/2)*(x^2)^1*((0:ℝ))^0 : ℝ) : ℂ) := by
  rw [numPoly2 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower3 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^3 = ⟨(-3)*(x)^1*(y)^2 + (1)*(x)^3*(y)^0,(-1)*(x)^0*(y)^3 + (3)*(x)^2*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 2, zPower2]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal3 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 3 (numeratorSeries x) = ((x*((1/2)*(x^2)^0*((0:ℝ))^0 + (-1/2)*(x^2)^1*((0:ℝ))^0) : ℝ) : ℂ) := by
  rw [numPoly3 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower4 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^4 = ⟨(1)*(x)^0*(y)^4 + (-6)*(x)^2*(y)^2 + (1)*(x)^4*(y)^0,(-4)*(x)^1*(y)^3 + (4)*(x)^3*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 3, zPower3]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal4 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 4 (numeratorSeries x) = (((-1/8)*(x^2)^0*((0:ℝ))^0 + (3/4)*(x^2)^1*((0:ℝ))^0 + (-5/8)*(x^2)^2*((0:ℝ))^0 : ℝ) : ℂ) := by
  rw [numPoly4 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower5 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^5 = ⟨(5)*(x)^1*(y)^4 + (-10)*(x)^3*(y)^2 + (1)*(x)^5*(y)^0,(1)*(x)^0*(y)^5 + (-10)*(x)^2*(y)^3 + (5)*(x)^4*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 4, zPower4]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal5 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 5 (numeratorSeries x) = ((x*((-3/8)*(x^2)^0*((0:ℝ))^0 + (5/4)*(x^2)^1*((0:ℝ))^0 + (-7/8)*(x^2)^2*((0:ℝ))^0) : ℝ) : ℂ) := by
  rw [numPoly5 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower6 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^6 = ⟨(-1)*(x)^0*(y)^6 + (15)*(x)^2*(y)^4 + (-15)*(x)^4*(y)^2 + (1)*(x)^6*(y)^0,(6)*(x)^1*(y)^5 + (-20)*(x)^3*(y)^3 + (6)*(x)^5*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 5, zPower5]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal6 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 6 (numeratorSeries x) = (((1/16)*(x^2)^0*((0:ℝ))^0 + (-15/16)*(x^2)^1*((0:ℝ))^0 + (35/16)*(x^2)^2*((0:ℝ))^0 + (-21/16)*(x^2)^3*((0:ℝ))^0 : ℝ) : ℂ) := by
  rw [numPoly6 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower7 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^7 = ⟨(-7)*(x)^1*(y)^6 + (35)*(x)^3*(y)^4 + (-21)*(x)^5*(y)^2 + (1)*(x)^7*(y)^0,(-1)*(x)^0*(y)^7 + (21)*(x)^2*(y)^5 + (-35)*(x)^4*(y)^3 + (7)*(x)^6*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 6, zPower6]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal7 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 7 (numeratorSeries x) = ((x*((5/16)*(x^2)^0*((0:ℝ))^0 + (-35/16)*(x^2)^1*((0:ℝ))^0 + (63/16)*(x^2)^2*((0:ℝ))^0 + (-33/16)*(x^2)^3*((0:ℝ))^0) : ℝ) : ℂ) := by
  rw [numPoly7 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower8 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^8 = ⟨(1)*(x)^0*(y)^8 + (-28)*(x)^2*(y)^6 + (70)*(x)^4*(y)^4 + (-28)*(x)^6*(y)^2 + (1)*(x)^8*(y)^0,(-8)*(x)^1*(y)^7 + (56)*(x)^3*(y)^5 + (-56)*(x)^5*(y)^3 + (8)*(x)^7*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 7, zPower7]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal8 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 8 (numeratorSeries x) = (((-5/128)*(x^2)^0*((0:ℝ))^0 + (35/32)*(x^2)^1*((0:ℝ))^0 + (-315/64)*(x^2)^2*((0:ℝ))^0 + (231/32)*(x^2)^3*((0:ℝ))^0 + (-429/128)*(x^2)^4*((0:ℝ))^0 : ℝ) : ℂ) := by
  rw [numPoly8 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower9 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^9 = ⟨(9)*(x)^1*(y)^8 + (-84)*(x)^3*(y)^6 + (126)*(x)^5*(y)^4 + (-36)*(x)^7*(y)^2 + (1)*(x)^9*(y)^0,(1)*(x)^0*(y)^9 + (-36)*(x)^2*(y)^7 + (126)*(x)^4*(y)^5 + (-84)*(x)^6*(y)^3 + (9)*(x)^8*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 8, zPower8]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal9 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 9 (numeratorSeries x) = ((x*((-35/128)*(x^2)^0*((0:ℝ))^0 + (105/32)*(x^2)^1*((0:ℝ))^0 + (-693/64)*(x^2)^2*((0:ℝ))^0 + (429/32)*(x^2)^3*((0:ℝ))^0 + (-715/128)*(x^2)^4*((0:ℝ))^0) : ℝ) : ℂ) := by
  rw [numPoly9 x hx]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem zPower10 (x y : ℝ) :
    (⟨x,y⟩ : ℂ)^10 = ⟨(-1)*(x)^0*(y)^10 + (45)*(x)^2*(y)^8 + (-210)*(x)^4*(y)^6 + (210)*(x)^6*(y)^4 + (-45)*(x)^8*(y)^2 + (1)*(x)^10*(y)^0,(10)*(x)^1*(y)^9 + (-120)*(x)^3*(y)^7 + (252)*(x)^5*(y)^5 + (-120)*(x)^7*(y)^3 + (10)*(x)^9*(y)^1⟩ := by
  rw [pow_succ (⟨x,y⟩ : ℂ) 9, zPower9]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nReal10 (x : ℝ) (hx : |x| ≤ 1) :
    coeff 10 (numeratorSeries x) = (((7/256)*(x^2)^0*((0:ℝ))^0 + (-315/256)*(x^2)^1*((0:ℝ))^0 + (1155/128)*(x^2)^2*((0:ℝ))^0 + (-3003/128)*(x^2)^3*((0:ℝ))^0 + (6435/256)*(x^2)^4*((0:ℝ))^0 + (-2431/256)*(x^2)^5*((0:ℝ))^0 : ℝ) : ℂ) := by
  rw [numPoly10 x hx]; push_cast; ring

noncomputable def cartCoef (x y : ℝ) (n : ℕ) := kernelCoef (rootFactor x) (star (rootFactor x)) (⟨x,y⟩ : ℂ) n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair0 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 0 = ⟨(1)*(x^2)^0*(y^2)^0,x*y*(0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx,
    zPower0]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy0 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 0‖^2 = (1)*(x^2)^0*(y^2)^0 := by
  rw [cartPair0 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair1 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 1 = ⟨x*((1)*(x^2)^0*(y^2)^0),y*((2)*(x^2)^0*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx,
    zPower0, zPower1]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy1 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 1‖^2 = (4)*(x^2)^0*(y^2)^1 + (1)*(x^2)^1*(y^2)^0 := by
  rw [cartPair1 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair2 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 2 = ⟨(1/2)*(x^2)^0*(y^2)^0 + (-3)*(x^2)^0*(y^2)^1 + (1/2)*(x^2)^1*(y^2)^0,x*y*((4)*(x^2)^0*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx, nReal2 x hx,
    zPower0, zPower1, zPower2]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy2 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 2‖^2 = (1/4)*(x^2)^0*(y^2)^0 + (-3)*(x^2)^0*(y^2)^1 + (9)*(x^2)^0*(y^2)^2 + (1/2)*(x^2)^1*(y^2)^0 + (13)*(x^2)^1*(y^2)^1 + (1/4)*(x^2)^2*(y^2)^0 := by
  rw [cartPair2 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair3 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 3 = ⟨x*((3/2)*(x^2)^0*(y^2)^0 + (-9)*(x^2)^0*(y^2)^1 + (-1/2)*(x^2)^1*(y^2)^0),y*((1)*(x^2)^0*(y^2)^0 + (-4)*(x^2)^0*(y^2)^1 + (5)*(x^2)^1*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx, nReal2 x hx, nReal3 x hx,
    zPower0, zPower1, zPower2, zPower3]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy3 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 3‖^2 = (1)*(x^2)^0*(y^2)^1 + (-8)*(x^2)^0*(y^2)^2 + (16)*(x^2)^0*(y^2)^3 + (9/4)*(x^2)^1*(y^2)^0 + (-17)*(x^2)^1*(y^2)^1 + (41)*(x^2)^1*(y^2)^2 + (-3/2)*(x^2)^2*(y^2)^0 + (34)*(x^2)^2*(y^2)^1 + (1/4)*(x^2)^3*(y^2)^0 := by
  rw [cartPair3 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair4 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 4 = ⟨(-1/8)*(x^2)^0*(y^2)^0 + (-3/2)*(x^2)^0*(y^2)^1 + (5)*(x^2)^0*(y^2)^2 + (13/4)*(x^2)^1*(y^2)^0 + (-33/2)*(x^2)^1*(y^2)^1 + (-17/8)*(x^2)^2*(y^2)^0,x*y*((4)*(x^2)^0*(y^2)^0 + (-16)*(x^2)^0*(y^2)^1 + (4)*(x^2)^1*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx, nReal2 x hx, nReal3 x hx, nReal4 x hx,
    zPower0, zPower1, zPower2, zPower3, zPower4]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy4 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 4‖^2 = (1/64)*(x^2)^0*(y^2)^0 + (3/8)*(x^2)^0*(y^2)^1 + (1)*(x^2)^0*(y^2)^2 + (-15)*(x^2)^0*(y^2)^3 + (25)*(x^2)^0*(y^2)^4 + (-13/16)*(x^2)^1*(y^2)^0 + (83/8)*(x^2)^1*(y^2)^1 + (-46)*(x^2)^1*(y^2)^2 + (91)*(x^2)^1*(y^2)^3 + (355/32)*(x^2)^2*(y^2)^0 + (-551/8)*(x^2)^2*(y^2)^1 + (123)*(x^2)^2*(y^2)^2 + (-221/16)*(x^2)^3*(y^2)^0 + (689/8)*(x^2)^3*(y^2)^1 + (289/64)*(x^2)^4*(y^2)^0 := by
  rw [cartPair4 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair5 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 5 = ⟨x*((-5/8)*(x^2)^0*(y^2)^0 + (-15/2)*(x^2)^0*(y^2)^1 + (25)*(x^2)^0*(y^2)^2 + (25/4)*(x^2)^1*(y^2)^0 + (-45/2)*(x^2)^1*(y^2)^1 + (-37/8)*(x^2)^2*(y^2)^0),y*((-1/4)*(x^2)^0*(y^2)^0 + (-2)*(x^2)^0*(y^2)^1 + (6)*(x^2)^0*(y^2)^2 + (21/2)*(x^2)^1*(y^2)^0 + (-38)*(x^2)^1*(y^2)^1 + (-1/4)*(x^2)^2*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx, nReal2 x hx, nReal3 x hx, nReal4 x hx, nReal5 x hx,
    zPower0, zPower1, zPower2, zPower3, zPower4, zPower5]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy5 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 5‖^2 = (1/16)*(x^2)^0*(y^2)^1 + (1)*(x^2)^0*(y^2)^2 + (1)*(x^2)^0*(y^2)^3 + (-24)*(x^2)^0*(y^2)^4 + (36)*(x^2)^0*(y^2)^5 + (25/64)*(x^2)^1*(y^2)^0 + (33/8)*(x^2)^1*(y^2)^1 + (2)*(x^2)^1*(y^2)^2 + (-97)*(x^2)^1*(y^2)^3 + (169)*(x^2)^1*(y^2)^4 + (-125/16)*(x^2)^2*(y^2)^0 + (179/4)*(x^2)^2*(y^2)^1 + (-147)*(x^2)^2*(y^2)^2 + (316)*(x^2)^2*(y^2)^3 + (1435/32)*(x^2)^3*(y^2)^0 + (-1737/8)*(x^2)^3*(y^2)^1 + (294)*(x^2)^3*(y^2)^2 + (-925/16)*(x^2)^4*(y^2)^0 + (3331/16)*(x^2)^4*(y^2)^1 + (1369/64)*(x^2)^5*(y^2)^0 := by
  rw [cartPair5 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair6 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 6 = ⟨(1/16)*(x^2)^0*(y^2)^0 + (3/8)*(x^2)^0*(y^2)^1 + (5/2)*(x^2)^0*(y^2)^2 + (-7)*(x^2)^0*(y^2)^3 + (-33/16)*(x^2)^1*(y^2)^0 + (-93/4)*(x^2)^1*(y^2)^1 + (145/2)*(x^2)^1*(y^2)^2 + (183/16)*(x^2)^2*(y^2)^0 + (-177/8)*(x^2)^2*(y^2)^1 + (-135/16)*(x^2)^3*(y^2)^0,x*y*((-3/2)*(x^2)^0*(y^2)^0 + (-12)*(x^2)^0*(y^2)^1 + (36)*(x^2)^0*(y^2)^2 + (23)*(x^2)^1*(y^2)^0 + (-68)*(x^2)^1*(y^2)^1 + (-19/2)*(x^2)^2*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx, nReal2 x hx, nReal3 x hx, nReal4 x hx, nReal5 x hx, nReal6 x hx,
    zPower0, zPower1, zPower2, zPower3, zPower4, zPower5, zPower6]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy6 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 6‖^2 = (1/256)*(x^2)^0*(y^2)^0 + (3/64)*(x^2)^0*(y^2)^1 + (29/64)*(x^2)^0*(y^2)^2 + (1)*(x^2)^0*(y^2)^3 + (1)*(x^2)^0*(y^2)^4 + (-35)*(x^2)^0*(y^2)^5 + (49)*(x^2)^0*(y^2)^6 + (-33/128)*(x^2)^1*(y^2)^0 + (-141/64)*(x^2)^1*(y^2)^1 + (277/16)*(x^2)^1*(y^2)^2 + (3)*(x^2)^1*(y^2)^3 + (-176)*(x^2)^1*(y^2)^4 + (281)*(x^2)^1*(y^2)^5 + (1455/256)*(x^2)^2*(y^2)^0 + (1047/32)*(x^2)^2*(y^2)^1 + (-2109/32)*(x^2)^2*(y^2)^2 + (-354)*(x^2)^2*(y^2)^3 + (670)*(x^2)^2*(y^2)^4 + (-3087/64)*(x^2)^3*(y^2)^0 + (3539/32)*(x^2)^3*(y^2)^1 + (-4079/16)*(x^2)^3*(y^2)^2 + (850)*(x^2)^3*(y^2)^3 + (42399/256)*(x^2)^4*(y^2)^0 + (-35249/64)*(x^2)^4*(y^2)^1 + (35717/64)*(x^2)^4*(y^2)^2 + (-24705/128)*(x^2)^5*(y^2)^0 + (29671/64)*(x^2)^5*(y^2)^1 + (18225/256)*(x^2)^6*(y^2)^0 := by
  rw [cartPair6 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair7 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 7 = ⟨x*((7/16)*(x^2)^0*(y^2)^0 + (21/8)*(x^2)^0*(y^2)^1 + (35/2)*(x^2)^0*(y^2)^2 + (-49)*(x^2)^0*(y^2)^3 + (-91/16)*(x^2)^1*(y^2)^0 + (-231/4)*(x^2)^1*(y^2)^1 + (315/2)*(x^2)^1*(y^2)^2 + (329/16)*(x^2)^2*(y^2)^0 + (-63/8)*(x^2)^2*(y^2)^1 + (-229/16)*(x^2)^3*(y^2)^0),y*((1/8)*(x^2)^0*(y^2)^0 + (1/2)*(x^2)^0*(y^2)^1 + (3)*(x^2)^0*(y^2)^2 + (-8)*(x^2)^0*(y^2)^3 + (-45/8)*(x^2)^1*(y^2)^0 + (-43)*(x^2)^1*(y^2)^1 + (123)*(x^2)^1*(y^2)^2 + (367/8)*(x^2)^2*(y^2)^0 + (-195/2)*(x^2)^2*(y^2)^1 + (-211/8)*(x^2)^3*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx, nReal2 x hx, nReal3 x hx, nReal4 x hx, nReal5 x hx, nReal6 x hx, nReal7 x hx,
    zPower0, zPower1, zPower2, zPower3, zPower4, zPower5, zPower6, zPower7]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy7 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 7‖^2 = (1/64)*(x^2)^0*(y^2)^1 + (1/8)*(x^2)^0*(y^2)^2 + (1)*(x^2)^0*(y^2)^3 + (1)*(x^2)^0*(y^2)^4 + (1)*(x^2)^0*(y^2)^5 + (-48)*(x^2)^0*(y^2)^6 + (64)*(x^2)^0*(y^2)^7 + (49/256)*(x^2)^1*(y^2)^0 + (57/64)*(x^2)^1*(y^2)^1 + (373/64)*(x^2)^1*(y^2)^2 + (3)*(x^2)^1*(y^2)^3 + (4)*(x^2)^1*(y^2)^4 + (-289)*(x^2)^1*(y^2)^5 + (433)*(x^2)^1*(y^2)^6 + (-637/128)*(x^2)^2*(y^2)^0 + (-1193/32)*(x^2)^2*(y^2)^1 + (2253/16)*(x^2)^2*(y^2)^2 + (6)*(x^2)^2*(y^2)^3 + (-725)*(x^2)^2*(y^2)^4 + (1254)*(x^2)^2*(y^2)^5 + (12887/256)*(x^2)^3*(y^2)^0 + (7529/32)*(x^2)^3*(y^2)^1 + (-20893/32)*(x^2)^3*(y^2)^2 + (-970)*(x^2)^3*(y^2)^3 + (2015)*(x^2)^3*(y^2)^4 + (-15771/64)*(x^2)^4*(y^2)^0 + (2605/64)*(x^2)^4*(y^2)^1 + (3335/16)*(x^2)^4*(y^2)^2 + (1940)*(x^2)^4*(y^2)^3 + (149919/256)*(x^2)^5*(y^2)^0 + (-69803/64)*(x^2)^5*(y^2)^1 + (44589/64)*(x^2)^5*(y^2)^2 + (-75341/128)*(x^2)^6*(y^2)^0 + (14737/16)*(x^2)^6*(y^2)^1 + (52441/256)*(x^2)^7*(y^2)^0 := by
  rw [cartPair7 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair8 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 8 = ⟨(-5/128)*(x^2)^0*(y^2)^0 + (-3/16)*(x^2)^0*(y^2)^1 + (-5/8)*(x^2)^0*(y^2)^2 + (-7/2)*(x^2)^0*(y^2)^3 + (9)*(x^2)^0*(y^2)^4 + (61/32)*(x^2)^1*(y^2)^0 + (177/16)*(x^2)^1*(y^2)^1 + (285/4)*(x^2)^1*(y^2)^2 + (-385/2)*(x^2)^1*(y^2)^3 + (-911/64)*(x^2)^2*(y^2)^0 + (-2025/16)*(x^2)^2*(y^2)^1 + (2235/8)*(x^2)^2*(y^2)^2 + (1181/32)*(x^2)^3*(y^2)^0 + (507/16)*(x^2)^3*(y^2)^1 + (-3013/128)*(x^2)^4*(y^2)^0,x*y*((1)*(x^2)^0*(y^2)^0 + (4)*(x^2)^0*(y^2)^1 + (24)*(x^2)^0*(y^2)^2 + (-64)*(x^2)^0*(y^2)^3 + (-17)*(x^2)^1*(y^2)^0 + (-120)*(x^2)^1*(y^2)^1 + (312)*(x^2)^1*(y^2)^2 + (87)*(x^2)^2*(y^2)^0 + (-108)*(x^2)^2*(y^2)^1 + (-55)*(x^2)^3*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx, nReal2 x hx, nReal3 x hx, nReal4 x hx, nReal5 x hx, nReal6 x hx, nReal7 x hx, nReal8 x hx,
    zPower0, zPower1, zPower2, zPower3, zPower4, zPower5, zPower6, zPower7, zPower8]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy8 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 8‖^2 = (25/16384)*(x^2)^0*(y^2)^0 + (15/1024)*(x^2)^0*(y^2)^1 + (43/512)*(x^2)^0*(y^2)^2 + (65/128)*(x^2)^0*(y^2)^3 + (1)*(x^2)^0*(y^2)^4 + (1)*(x^2)^0*(y^2)^5 + (1)*(x^2)^0*(y^2)^6 + (-63)*(x^2)^0*(y^2)^7 + (81)*(x^2)^0*(y^2)^8 + (-305/2048)*(x^2)^1*(y^2)^0 + (-593/1024)*(x^2)^1*(y^2)^1 + (-1049/256)*(x^2)^1*(y^2)^2 + (3219/128)*(x^2)^1*(y^2)^3 + (4)*(x^2)^1*(y^2)^4 + (5)*(x^2)^1*(y^2)^5 + (-442)*(x^2)^1*(y^2)^6 + (631)*(x^2)^1*(y^2)^7 + (19439/4096)*(x^2)^2*(y^2)^0 + (23963/1024)*(x^2)^2*(y^2)^1 + (31461/512)*(x^2)^2*(y^2)^2 + (-10011/64)*(x^2)^2*(y^2)^3 + (10)*(x^2)^2*(y^2)^4 + (-1329)*(x^2)^2*(y^2)^5 + (2149)*(x^2)^2*(y^2)^6 + (-117047/2048)*(x^2)^3*(y^2)^0 + (-359189/1024)*(x^2)^3*(y^2)^1 + (94529/128)*(x^2)^3*(y^2)^2 + (27667/64)*(x^2)^3*(y^2)^3 + (-2220)*(x^2)^3*(y^2)^4 + (4179)*(x^2)^3*(y^2)^5 + (2827563/8192)*(x^2)^4*(y^2)^0 + (1516813/1024)*(x^2)^4*(y^2)^1 + (-1839995/512)*(x^2)^4*(y^2)^2 + (-342715/128)*(x^2)^4*(y^2)^3 + (5075)*(x^2)^4*(y^2)^4 + (-2335575/2048)*(x^2)^5*(y^2)^0 + (-1357619/1024)*(x^2)^5*(y^2)^1 + (935463/256)*(x^2)^5*(y^2)^2 + (526327/128)*(x^2)^5*(y^2)^3 + (8323887/4096)*(x^2)^6*(y^2)^0 + (-1303287/1024)*(x^2)^6*(y^2)^1 + (-137397/512)*(x^2)^6*(y^2)^2 + (-3558353/2048)*(x^2)^7*(y^2)^0 + (1570009/1024)*(x^2)^7*(y^2)^1 + (9078169/16384)*(x^2)^8*(y^2)^0 := by
  rw [cartPair8 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair9 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 9 = ⟨x*((-45/128)*(x^2)^0*(y^2)^0 + (-27/16)*(x^2)^0*(y^2)^1 + (-45/8)*(x^2)^0*(y^2)^2 + (-63/2)*(x^2)^0*(y^2)^3 + (81)*(x^2)^0*(y^2)^4 + (213/32)*(x^2)^1*(y^2)^0 + (585/16)*(x^2)^1*(y^2)^1 + (885/4)*(x^2)^1*(y^2)^2 + (-1113/2)*(x^2)^1*(y^2)^3 + (-2151/64)*(x^2)^2*(y^2)^0 + (-4113/16)*(x^2)^2*(y^2)^1 + (3315/8)*(x^2)^2*(y^2)^2 + (2133/32)*(x^2)^3*(y^2)^0 + (1827/16)*(x^2)^3*(y^2)^1 + (-4909/128)*(x^2)^4*(y^2)^0),y*((-5/64)*(x^2)^0*(y^2)^0 + (-1/4)*(x^2)^0*(y^2)^1 + (-3/4)*(x^2)^0*(y^2)^2 + (-4)*(x^2)^0*(y^2)^3 + (10)*(x^2)^0*(y^2)^4 + (77/16)*(x^2)^1*(y^2)^0 + (75/4)*(x^2)^1*(y^2)^1 + (219/2)*(x^2)^1*(y^2)^2 + (-284)*(x^2)^1*(y^2)^3 + (-1455/32)*(x^2)^2*(y^2)^0 + (-1155/4)*(x^2)^2*(y^2)^1 + (2589/4)*(x^2)^2*(y^2)^2 + (2573/16)*(x^2)^3*(y^2)^0 + (-263/4)*(x^2)^3*(y^2)^1 + (-6533/64)*(x^2)^4*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx, nReal2 x hx, nReal3 x hx, nReal4 x hx, nReal5 x hx, nReal6 x hx, nReal7 x hx, nReal8 x hx, nReal9 x hx,
    zPower0, zPower1, zPower2, zPower3, zPower4, zPower5, zPower6, zPower7, zPower8, zPower9]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy9 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 9‖^2 = (25/4096)*(x^2)^0*(y^2)^1 + (5/128)*(x^2)^0*(y^2)^2 + (23/128)*(x^2)^0*(y^2)^3 + (1)*(x^2)^0*(y^2)^4 + (1)*(x^2)^0*(y^2)^5 + (1)*(x^2)^0*(y^2)^6 + (1)*(x^2)^0*(y^2)^7 + (-80)*(x^2)^0*(y^2)^8 + (100)*(x^2)^0*(y^2)^9 + (2025/16384)*(x^2)^1*(y^2)^0 + (445/1024)*(x^2)^1*(y^2)^1 + (751/512)*(x^2)^1*(y^2)^2 + (951/128)*(x^2)^1*(y^2)^3 + (4)*(x^2)^1*(y^2)^4 + (5)*(x^2)^1*(y^2)^5 + (6)*(x^2)^1*(y^2)^6 + (-641)*(x^2)^1*(y^2)^7 + (881)*(x^2)^1*(y^2)^8 + (-9585/2048)*(x^2)^2*(y^2)^0 + (-9169/512)*(x^2)^2*(y^2)^1 + (-27015/256)*(x^2)^2*(y^2)^2 + (10587/32)*(x^2)^2*(y^2)^3 + (10)*(x^2)^2*(y^2)^4 + (15)*(x^2)^2*(y^2)^5 + (-2247)*(x^2)^2*(y^2)^6 + (3448)*(x^2)^2*(y^2)^7 + (278271/4096)*(x^2)^3*(y^2)^0 + (325789/1024)*(x^2)^3*(y^2)^1 + (349241/512)*(x^2)^3*(y^2)^2 + (-152513/64)*(x^2)^3*(y^2)^3 + (20)*(x^2)^3*(y^2)^4 + (-4501)*(x^2)^3*(y^2)^5 + (7868)*(x^2)^3*(y^2)^6 + (-1012311/2048)*(x^2)^4*(y^2)^0 + (-5230399/2048)*(x^2)^4*(y^2)^1 + (19345/8)*(x^2)^4*(y^2)^2 + (754815/128)*(x^2)^4*(y^2)^3 + (-5635)*(x^2)^4*(y^2)^4 + (11536)*(x^2)^4*(y^2)^5 + (16743771/8192)*(x^2)^5*(y^2)^0 + (8393551/1024)*(x^2)^5*(y^2)^1 + (-7277487/512)*(x^2)^5*(y^2)^2 + (-1343685/128)*(x^2)^5*(y^2)^3 + (11270)*(x^2)^5*(y^2)^4 + (-10221783/2048)*(x^2)^6*(y^2)^0 + (-2459201/256)*(x^2)^6*(y^2)^1 + (4446061/256)*(x^2)^6*(y^2)^2 + (608071/64)*(x^2)^6*(y^2)^3 + (28758015/4096)*(x^2)^7*(y^2)^0 + (2159863/1024)*(x^2)^7*(y^2)^1 + (-2724761/512)*(x^2)^7*(y^2)^2 + (-10470897/2048)*(x^2)^8*(y^2)^0 + (6805117/4096)*(x^2)^8*(y^2)^1 + (24098281/16384)*(x^2)^9*(y^2)^0 := by
  rw [cartPair9 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartPair10 (x y : ℝ) (hx : |x| ≤ 1) :
    cartCoef x y 10 = ⟨(7/256)*(x^2)^0*(y^2)^0 + (15/128)*(x^2)^0*(y^2)^1 + (5/16)*(x^2)^0*(y^2)^2 + (7/8)*(x^2)^0*(y^2)^3 + (9/2)*(x^2)^0*(y^2)^4 + (-11)*(x^2)^0*(y^2)^5 + (-485/256)*(x^2)^1*(y^2)^0 + (-285/32)*(x^2)^1*(y^2)^1 + (-465/16)*(x^2)^1*(y^2)^2 + (-637/4)*(x^2)^1*(y^2)^3 + (801/2)*(x^2)^1*(y^2)^4 + (2615/128)*(x^2)^2*(y^2)^0 + (6705/64)*(x^2)^2*(y^2)^1 + (9315/16)*(x^2)^2*(y^2)^2 + (-10493/8)*(x^2)^2*(y^2)^3 + (-9785/128)*(x^2)^3*(y^2)^0 + (-15945/32)*(x^2)^3*(y^2)^1 + (7945/16)*(x^2)^3*(y^2)^2 + (31115/256)*(x^2)^4*(y^2)^0 + (34215/128)*(x^2)^4*(y^2)^1 + (-16041/256)*(x^2)^5*(y^2)^0,x*y*((-25/32)*(x^2)^0*(y^2)^0 + (-5/2)*(x^2)^0*(y^2)^1 + (-15/2)*(x^2)^0*(y^2)^2 + (-40)*(x^2)^0*(y^2)^3 + (100)*(x^2)^0*(y^2)^4 + (145/8)*(x^2)^1*(y^2)^0 + (135/2)*(x^2)^1*(y^2)^1 + (375)*(x^2)^1*(y^2)^2 + (-920)*(x^2)^1*(y^2)^3 + (-1803/16)*(x^2)^2*(y^2)^0 + (-1263/2)*(x^2)^2*(y^2)^1 + (2289/2)*(x^2)^2*(y^2)^2 + (2353/8)*(x^2)^3*(y^2)^0 + (173/2)*(x^2)^3*(y^2)^1 + (-5721/32)*(x^2)^4*(y^2)^0)⟩ := by
  rw [cartCoef, kernel_as_sum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverseCoef,
    nReal0 x hx, nReal1 x hx, nReal2 x hx, nReal3 x hx, nReal4 x hx, nReal5 x hx, nReal6 x hx, nReal7 x hx, nReal8 x hx, nReal9 x hx, nReal10 x hx,
    zPower0, zPower1, zPower2, zPower3, zPower4, zPower5, zPower6, zPower7, zPower8, zPower9, zPower10]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cartEnergy10 (x y : ℝ) (hx : |x| ≤ 1) :
    ‖cartCoef x y 10‖^2 = (49/65536)*(x^2)^0*(y^2)^0 + (105/16384)*(x^2)^0*(y^2)^1 + (505/16384)*(x^2)^0*(y^2)^2 + (31/256)*(x^2)^0*(y^2)^3 + (281/512)*(x^2)^0*(y^2)^4 + (1)*(x^2)^0*(y^2)^5 + (1)*(x^2)^0*(y^2)^6 + (1)*(x^2)^0*(y^2)^7 + (1)*(x^2)^0*(y^2)^8 + (-99)*(x^2)^0*(y^2)^9 + (121)*(x^2)^0*(y^2)^10 + (-3395/32768)*(x^2)^1*(y^2)^0 + (-5255/16384)*(x^2)^1*(y^2)^1 + (-1955/2048)*(x^2)^1*(y^2)^2 + (-1647/256)*(x^2)^1*(y^2)^3 + (8647/256)*(x^2)^1*(y^2)^4 + (5)*(x^2)^1*(y^2)^5 + (6)*(x^2)^1*(y^2)^6 + (7)*(x^2)^1*(y^2)^7 + (-892)*(x^2)^1*(y^2)^8 + (1189)*(x^2)^1*(y^2)^9 + (308445/65536)*(x^2)^2*(y^2)^0 + (65305/4096)*(x^2)^2*(y^2)^1 + (256035/4096)*(x^2)^2*(y^2)^2 + (23481/256)*(x^2)^2*(y^2)^3 + (-160045/512)*(x^2)^2*(y^2)^4 + (15)*(x^2)^2*(y^2)^5 + (21)*(x^2)^2*(y^2)^6 + (-3572)*(x^2)^2*(y^2)^7 + (5256)*(x^2)^2*(y^2)^8 + (-668385/8192)*(x^2)^3*(y^2)^0 + (-1234715/4096)*(x^2)^3*(y^2)^1 + (-2867065/2048)*(x^2)^3*(y^2)^2 + (738295/256)*(x^2)^3*(y^2)^3 + (167725/128)*(x^2)^3*(y^2)^4 + (35)*(x^2)^3*(y^2)^5 + (-8344)*(x^2)^3*(y^2)^6 + (13764)*(x^2)^3*(y^2)^7 + (23385705/32768)*(x^2)^4*(y^2)^0 + (24813335/8192)*(x^2)^4*(y^2)^1 + (54307315/8192)*(x^2)^4*(y^2)^2 + (-5090535/256)*(x^2)^4*(y^2)^3 + (-1185425/512)*(x^2)^4*(y^2)^4 + (-12530)*(x^2)^4*(y^2)^5 + (23646)*(x^2)^4*(y^2)^6 + (-58777081/16384)*(x^2)^5*(y^2)^0 + (-130496897/8192)*(x^2)^5*(y^2)^1 + (2187747/2048)*(x^2)^5*(y^2)^2 + (11734951/256)*(x^2)^5*(y^2)^3 + (-2703185/256)*(x^2)^5*(y^2)^4 + (27846)*(x^2)^5*(y^2)^5 + (362003785/32768)*(x^2)^6*(y^2)^0 + (167601669/4096)*(x^2)^6*(y^2)^1 + (-170284757/4096)*(x^2)^6*(y^2)^2 + (-13459537/256)*(x^2)^6*(y^2)^3 + (11331845/512)*(x^2)^6*(y^2)^4 + (-173203745/8192)*(x^2)^7*(y^2)^0 + (-197920631/4096)*(x^2)^7*(y^2)^1 + (118878121/2048)*(x^2)^7*(y^2)^2 + (7191601/256)*(x^2)^7*(y^2)^3 + (1595987965/65536)*(x^2)^8*(y^2)^0 + (364621041/16384)*(x^2)^8*(y^2)^1 + (-355643031/16384)*(x^2)^8*(y^2)^2 + (-499115715/32768)*(x^2)^9*(y^2)^0 + (-25165359/16384)*(x^2)^9*(y^2)^1 + (257313681/65536)*(x^2)^10*(y^2)^0 := by
  rw [cartPair10 x y hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem prefix_cartesian (x y U V : ℝ) (hx : |x| ≤ 1)
    (hX : x^2=U*V) (hY : y^2=U*(1-V)) :
    (1-U)*(∑ n ∈ range 11, ‖cartCoef x y n‖^2/(2*n+1 : ℝ)) = prefixTen U V := by
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, cartEnergy0 x y hx, cartEnergy1 x y hx, cartEnergy2 x y hx, cartEnergy3 x y hx, cartEnergy4 x y hx, cartEnergy5 x y hx, cartEnergy6 x y hx, cartEnergy7 x y hx, cartEnergy8 x y hx, cartEnergy9 x y hx, cartEnergy10 x y hx]
  rw [hX, hY]
  unfold prefixTen
  push_cast
  ring

end DiskIntegral

namespace DiskIntegral
open Finset
theorem actual_prefix_ten {R : ℝ} (s : ℝ) (hR : 0 ≤ R) (hq : R ≤ 29/50) :
    (1-R^2)*(∑ n ∈ range 11, ‖diskCoef R s n‖^2/(2*n+1 : ℝ)) ≤
    685752361/651755520 - (3/25 + 11/50 * Real.cos s^2)*R^2 := by
  have hx : |R*Real.cos s| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hR]
    exact (mul_le_of_le_one_right hR (Real.abs_cos_le_one s)).trans (by linarith)
  have hz : (R:ℂ)*phase (-s) = ⟨R*Real.cos s,-R*Real.sin s⟩ := by
    apply Complex.ext <;> simp [phase, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im] <;> ring
  have hcoef (n : ℕ) : diskCoef R s n = cartCoef (R*Real.cos s) (-R*Real.sin s) n := by
    simp only [diskCoef, cartCoef, hz]
  simp_rw [hcoef]
  rw [prefix_cartesian (U := R^2) (V := Real.cos s^2) _ _ hx (by ring)
    (by rw [show 1-Real.cos s^2=Real.sin s^2 by linarith [Real.sin_sq_add_cos_sq s]]; ring)]
  apply prefix_ten_bound <;> first | positivity | nlinarith [mul_self_le_mul_self hR hq, Real.sin_sq_add_cos_sq s, sq_nonneg (Real.sin s)]
end DiskIntegral

namespace DiskIntegral
open MeasureTheory Set

theorem integrate_radial_powers (k : ℕ → ℕ) (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (F : ℝ → ℝ)
    (hF : IntegrableOn F (Ioo 0 1))
    (h : ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun n => d n*r^(k n)) (F r)) :
    HasSum (fun n => d n/(k n+1 : ℝ)) (∫ r in (0 : ℝ)..1, F r) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  let f (n : ℕ) (r : ℝ) := d n*r^(k n)
  have hai : ∀ᵐ r ∂μ, r ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hh : ∀ᵐ r ∂μ, HasSum (fun n => f n r) (F r) := hai.mono h
  have hsum := hasSum_integral_of_dominated_convergence (μ := μ) (F := f) (f := F) f
    (fun n => (show Continuous (f n) by dsimp [f]; fun_prop).aestronglyMeasurable)
    (fun n => hai.mono (fun r hr => le_of_eq (Real.norm_of_nonneg (mul_nonneg (hd n) (pow_nonneg hr.1.le _)))))
    (hh.mono (fun _ hr => hr.summable))
    (hF.congr (hh.mono (fun _ hr => hr.tsum_eq.symm))) hh
  have eq_int (q : ℝ → ℝ) : (∫ r, q r ∂μ) = ∫ r in (0:ℝ)..1, q r := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [eq_int] at hsum
  apply hsum.congr_fun
  intro n
  rw [eq_int, show f n = (fun r : ℝ => d n*r^(k n)) from rfl,
    intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  simp
  <;> ring

end DiskIntegral

namespace DiskIntegral
open OMA.S_mo_365805 Real MeasureTheory Set

theorem radial_integrable {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (s : ℝ) :
    IntegrableOn (fun r => (2*Real.pi)⁻¹ * ∫ a in 0..2*Real.pi, A R s r a) (Ioo 0 1) := by
  let c (r : ℝ) := max 0 (min 1 r)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hbound (r : ℝ) : 0 ≤ c r ∧ c r ≤ 1 := by
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hd (r a : ℝ) : 0 < 1+(c r)^2*R^2-2*c r*R*Real.cos a := by
    have h₁ : c r*R ≤ R := mul_le_of_le_one_left hR (hbound r).2
    have h₂ : 2*c r*R ≥ 0 := by have := (hbound r).1; positivity
    have h₃ := mul_le_mul_of_nonneg_left (Real.cos_le_one a) h₂
    nlinarith [sq_pos_of_pos (show 0 < 1-c r*R by linarith)]
  have hcont : Continuous (fun p : ℝ × ℝ => A R s (c p.1) p.2) := by
    unfold A
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun p => pow_ne_zero _ (hd _ _).ne'
  have hcl := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r a => A R s (c r) a) (μ := volume) hcont 0 (2*Real.pi)
  have hi := ((continuous_const.mul hcl : Continuous (fun r => (2*Real.pi)⁻¹ *
    ∫ a in 0..2*Real.pi, A R s (c r) a)).integrableOn_Icc (μ := volume)
      (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  apply hi.congr_fun _ measurableSet_Ioo
  intro r hr
  simp [c, min_eq_right hr.2.le, max_eq_right hr.1.le]

end DiskIntegral

namespace DiskIntegral
open OMA.S_mo_365805

theorem disk_energy {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (s : ℝ) :
    G R s = 2*Real.pi*(1-R^2) *
      ∑' n : ℕ, ‖diskCoef R s n‖^2 / (2*n+1 : ℝ) := by
  let F (r : ℝ) := ∫ a in 0..2*Real.pi, A R s r a
  have h := integrate_radial_powers (fun n => 2*n) (fun n => ‖diskCoef R s n‖^2)
    (fun n => sq_nonneg _) (fun r => (2*Real.pi)⁻¹ * F r) (radial_integrable hR hR1 s)
    (fun r hr => ring_energy s (by simpa only [abs_of_nonneg hR] using hR1.le) hr.1.le hr.2)
  push_cast at h
  rw [h.tsum_eq, intervalIntegral.integral_const_mul, G]
  dsimp only [F]
  have hpi : (2*Real.pi) ≠ 0 := by positivity
  field_simp

end DiskIntegral

namespace DiskIntegral
open scoped BigOperators

def halfCoef : ℕ → ℚ
  | 0 => 1
  | n+1 => halfCoef n * (1/2 - n) / (n+1)

theorem complex_halfCoef (n : ℕ) : Ring.choose (1/2 : ℂ) n = (halfCoef n : ℂ) := by
  induction n with
  | zero => simp [halfCoef]
  | succ n ih =>
    have h := Ring.choose_smul_choose (1/2 : ℂ) (Nat.le_succ n)
    simp only [Nat.choose_succ_self_right, show n.succ - n = 1 by omega, Ring.choose_one_right,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ih] at h
    rw [halfCoef]
    push_cast
    apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero n)).mpr
    simpa only [mul_comm] using h

theorem center_number :
    (330559/50000 : ℝ) < (2*Real.pi) *
      ∑ n ∈ Finset.range 16, ‖Ring.choose (1/2 : ℂ) n‖^2 / (4*n+1 : ℝ) := by
  simp only [complex_halfCoef, Complex.norm_ratCast, sq_abs]
  let v : ℝ := ∑ n ∈ Finset.range 16, (halfCoef n : ℝ)^2 / (4*n+1 : ℝ)
  change _ < 2*Real.pi*v
  have h : (330559/50000 : ℝ) < 2*(3141592/1000000)*v := by
    norm_num [v, Finset.sum_range_succ, halfCoef]
  have hv0 : 0 < v := by linarith
  have hp := Real.pi_gt_d6
  linarith [mul_lt_mul_of_pos_right hp hv0]

end DiskIntegral

namespace DiskIntegral
open Finset

noncomputable def absHalf (n : ℕ) : ℝ := |(halfCoef n : ℝ)|

theorem absHalf_succ (n : ℕ) (hn : 1 ≤ n) :
    absHalf (n+1) = absHalf n * (n-1/2 : ℝ) / (n+1 : ℝ) := by
  have h : (1/2 : ℝ) - n ≤ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold absHalf
  rw [halfCoef]; push_cast
  rw [abs_div, abs_mul, abs_of_nonpos h, abs_of_pos (by positivity : 0 < (n+1 : ℝ))]
  ring

theorem absHalf_mass_id (n : ℕ) :
    (∑ i ∈ range (n+2), absHalf i) + (2*n+1 : ℝ)*absHalf (n+1) = 2 := by
  induction n with
  | zero => norm_num [sum_range_succ, absHalf, halfCoef]
  | succ n ih =>
    have he := absHalf_succ (n+1) (by omega)
    rw [eq_div_iff (by positivity)] at he
    rw [show n.succ+2 = (n+2)+1 by omega, sum_range_succ]
    push_cast
    push_cast at he
    linear_combination ih + 2*he

theorem absHalf_mass : Summable absHalf ∧ (∑' n, absHalf n) ≤ 2 := by
  have h (k : ℕ) : ∑ i ∈ range k, absHalf i ≤ 2 := by
    match k with
    | 0 => simp
    | 1 => norm_num [absHalf, halfCoef]
    | n+2 =>
      have hpos : 0 ≤ (2*n+1 : ℝ)*absHalf (n+1) := mul_nonneg (by positivity) (abs_nonneg _)
      linarith [absHalf_mass_id n]
  have hs := summable_of_sum_range_le (fun n => show 0 ≤ absHalf n from abs_nonneg _) h
  exact ⟨hs, hs.tsum_le_of_sum_range_le h⟩

theorem absHalf_antitone : Antitone absHalf := by
  apply antitone_nat_of_succ_le
  intro n
  cases n with
  | zero => norm_num [absHalf, halfCoef]
  | succ n =>
    rw [absHalf_succ _ (by omega)]
    apply (div_le_iff₀ (by positivity)).mpr
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith

end DiskIntegral

namespace DiskIntegral
open Finset Complex

noncomputable def realConv (b c : ℕ → ℝ) (n : ℕ) := ∑ k ∈ antidiagonal n, b k.1*c k.2
noncomputable def geoCoef (q : ℝ) (n : ℕ) : ℝ := (n+1)*q^n
noncomputable def majorCoef (q : ℝ) := realConv (realConv absHalf absHalf) (geoCoef q)

theorem norm_conv_le {b c : ℕ → ℂ} {B C : ℕ → ℝ}
    (hb : ∀ i, ‖b i‖ ≤ B i) (hc : ∀ i, ‖c i‖ ≤ C i) (n : ℕ) :
    ‖conv b c n‖ ≤ realConv B C n := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hb _) (hc _) (norm_nonneg _) ((norm_nonneg _).trans (hb _))

theorem diskCoef_le {R q : ℝ} (s : ℝ) (hR : |R| ≤ q) (hq : q ≤ 1) (n : ℕ) :
    ‖diskCoef R s n‖ ≤ majorCoef q n := by
  have hx : |R*Real.cos s| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (hR.trans hq) (Real.abs_cos_le_one s) (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ))
  have hrad (v : ℂ) (hv : ‖v‖ = 1) (k : ℕ) : ‖radicalCoef v k‖ ≤ absHalf k := by
    rw [radicalCoef, complex_halfCoef, norm_mul, norm_pow, norm_neg, hv, one_pow, mul_one, Complex.norm_ratCast]; exact le_rfl
  apply norm_conv_le (norm_conv_le (hrad _ (root_norm hx)) (hrad _ ((norm_star _).trans (root_norm hx)))) _ n
  intro k
  simp only [inverseCoef, norm_mul, norm_pow, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, geoCoef]
  rw [show (k+1 : ℂ) = ((k+1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hR _) (by positivity)

theorem conv_sum {b c : ℕ → ℝ} {B C : ℝ} (hb : HasSum b B) (hc : HasSum c C) :
    HasSum (realConv b c) (B*C) := by
  have h := (summable_sum_mul_antidiagonal_of_summable_norm' hb.summable.norm hb.summable
    hc.summable.norm hc.summable).hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hb.summable.norm hc.summable.norm,
    hb.tsum_eq, hc.tsum_eq] at h
  exact h

theorem geo_sum {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) : HasSum (geoCoef q) (1/(1-q)^2) := by
  have h := (inv_square_sum (w := (q:ℂ)) (by simpa [abs_of_nonneg hq] using hq1)).mapL Complex.reCLM
  convert h using 1
  · funext n
    rw [show (n+1 : ℂ)*(q:ℂ)^n = (((n+1 : ℝ)*q^n : ℝ) : ℂ) by push_cast; rfl]
    rfl
  · rw [show (1:ℂ)/(1-(q:ℂ))^2 = (((1:ℝ)/(1-q)^2 : ℝ) : ℂ) by push_cast; rfl]
    rfl

theorem major_mass {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (majorCoef q) ∧ ∑' n, majorCoef q n ≤ 4/(1-q)^2 := by
  have h := conv_sum (conv_sum absHalf_mass.1.hasSum absHalf_mass.1.hasSum) (geo_sum hq hq1)
  refine ⟨h.summable, ?_⟩
  change (∑' n, realConv (realConv absHalf absHalf) (geoCoef q) n) ≤ _
  rw [h.tsum_eq]
  have hs0 : 0 ≤ ∑' n, absHalf n := tsum_nonneg (fun n => abs_nonneg _)
  have h2 := mul_le_mul absHalf_mass.2 absHalf_mass.2 hs0 (by norm_num)
  calc _ ≤ (2*2)*(1/(1-q)^2) := mul_le_mul_of_nonneg_right h2 (by positivity)
       _ = _ := by ring

end DiskIntegral

namespace DiskIntegral
open Finset

theorem truncation_bound (b : ℕ → ℂ) (D : ℕ → ℝ) (N : ℕ) (T : ℝ)
    (hD : Summable D) (hb : ∀ n, ‖b n‖ ≤ D n) (hT : ∀ n, N ≤ n → D n ≤ T)
    (hS : Summable (fun n : ℕ => ‖b n‖^2 / (2*n+1 : ℝ))) :
    (∑' n : ℕ, ‖b n‖^2 / (2*n+1 : ℝ)) ≤
      ∑ n ∈ range N, ‖b n‖^2 / (2*n+1 : ℝ) +
        T/(2*N+1 : ℝ)*((∑' n, D n) - ∑ n ∈ range N, D n) := by
  let E (n : ℕ) := ‖b n‖^2 / (2*n+1 : ℝ)
  have hDn (n : ℕ) := le_trans (norm_nonneg (b n)) (hb n)
  have hT0 := le_trans (hDn N) (hT N le_rfl)
  have hp (n : ℕ) : 0 < (2*n+1 : ℝ) := by positivity
  have hterm (i : ℕ) : E (i+N) ≤ (T/(2*N+1 : ℝ))*D (i+N) := by
    let n := i+N
    have hn : N ≤ n := by dsimp [n]; omega
    have he : ‖b n‖^2 ≤ T*D n := by
      rw [sq]
      exact mul_le_mul ((hb n).trans (hT n hn)) (hb n) (norm_nonneg _) hT0
    calc E n ≤ (T*D n)/(2*n+1 : ℝ) := (div_le_div_iff_of_pos_right (hp n)).mpr he
         _ ≤ (T*D n)/(2*N+1 : ℝ) := by
           apply div_le_div_of_nonneg_left (mul_nonneg hT0 (hDn n)) (hp N)
           exact_mod_cast (show 2*N+1 ≤ 2*n+1 by omega)
         _ = _ := by ring
  have h1 := (summable_nat_add_iff N).mpr hS
  have h2 := (summable_nat_add_iff N).mpr hD
  have hx := h1.tsum_le_tsum hterm (h2.mul_left (T/(2*N+1 : ℝ)))
  rw [tsum_mul_left] at hx
  have hde := hD.sum_add_tsum_nat_add N
  rw [show (∑' n, D n) - ∑ n ∈ range N, D n = ∑' i, D (i+N) by linarith]
  rw [← hS.sum_add_tsum_nat_add N]
  exact add_le_add (le_refl _) hx

end DiskIntegral

namespace DiskIntegral
open Finset

theorem split_tail_bound (b : ℕ → ℂ) (D : ℕ → ℝ) (L M : ℕ) {S : ℝ}
    (hD : Summable D) (hS : ∑' i, D i ≤ S) (hb : ∀ n, ‖b n‖ ≤ D n)
    (he : Summable (fun n : ℕ => ‖b n‖^2/(2*n+1 : ℝ))) :
    (∑' n : ℕ, ‖b n‖^2/(2*n+1 : ℝ)) ≤
      (∑ n ∈ range M, (if n < L then ‖b n‖^2 else D n^2)/(2*n+1 : ℝ)) +
      (S-∑ n ∈ range M, D n)^2/(2*M+1 : ℝ) := by
  let P := ∑ n ∈ range M, D n
  have hnon (i : ℕ) : 0 ≤ D i := (norm_nonneg _).trans (hb i)
  have htail : (∑' i, D (i+M)) = (∑' n, D n) - P := by
    have h := hD.sum_add_tsum_nat_add M; dsimp [P]; linarith
  have hle (n : ℕ) (hn : M ≤ n) : D n ≤ S-P := by
    have ht := ((summable_nat_add_iff M).mpr hD).le_tsum (n-M) (fun i _ => hnon (i+M))
    rw [Nat.sub_add_cancel hn, htail] at ht
    linarith
  have ht := truncation_bound b D M (S-P) hD hb hle he
  apply ht.trans
  apply add_le_add
  · apply sum_le_sum
    intro i _
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    split_ifs
    · rfl
    · exact pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
  · have hn : 0 ≤ S-P := (hnon M).trans (hle M le_rfl)
    calc (S-P)/(2*M+1 : ℝ)*((∑' i, D i)-P) ≤ (S-P)/(2*M+1 : ℝ)*(S-P) := by
           apply mul_le_mul_of_nonneg_left (sub_le_sub_right hS P) (by positivity)
         _ = _ := by ring

end DiskIntegral

namespace DiskIntegral
open OMA.S_mo_365805 Finset

theorem finite_disk_upper {R q : ℝ} (s : ℝ) (hR : 0 ≤ R) (hRq : R ≤ q) (hq : q < 1)
    (L M : ℕ) :
    G R s ≤ 2*Real.pi*(1-R^2) * ((∑ n ∈ range M,
      (if n < L then ‖diskCoef R s n‖^2 else (majorCoef q n)^2)/(2*n+1 : ℝ)) +
      (4/(1-q)^2 - ∑ n ∈ range M, majorCoef q n)^2/(2*M+1 : ℝ)) := by
  have hr := lt_of_le_of_lt hRq hq
  have hsum := integrate_radial_powers (fun n => 2*n) (fun n => ‖diskCoef R s n‖^2)
    (fun n => sq_nonneg _) _
    (radial_integrable hR hr s)
    (fun r hh => ring_energy s (by simpa [abs_of_nonneg hR] using hr.le) hh.1.le hh.2)
  push_cast at hsum
  rw [disk_energy hR hr]
  apply mul_le_mul_of_nonneg_left
  · have hd := major_mass (hR.trans hRq) hq
    exact split_tail_bound _ _ L M hd.1 hd.2
      (diskCoef_le s (by simpa [abs_of_nonneg hR] using hRq) hq.le) hsum.summable
  · have hh : R^2 ≤ 1 := by nlinarith [mul_self_le_mul_self hR hr.le]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hh)

end DiskIntegral

namespace DiskIntegral
open Finset

theorem energy_split (f b : ℕ → ℝ) (L k : ℕ) :
    (∑ n ∈ range (L+k), (if n < L then f n else b n)/(2*n+1 : ℝ)) =
    (∑ n ∈ range L, f n/(2*n+1 : ℝ)) +
    ∑ n ∈ range (L+k), (if L ≤ n then b n/(2*n+1 : ℝ) else 0) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    have hz : (∑ n ∈ range L, (if L ≤ n then b n/(2*n+1 : ℝ) else 0)) = 0 := by
      apply sum_eq_zero
      intro n hn
      exact if_neg (not_le.mpr (mem_range.mp hn))
    rw [hz, add_zero]
    apply sum_congr rfl
    intro n hn
    rw [if_pos (mem_range.mp hn)]
  | succ k ih =>
    rw [show L + (k+1) = (L+k)+1 by omega]
    simp only [sum_range_succ, ih, show ¬ L+k<L by omega,
      show L ≤ L+k by omega, if_false, if_true]
    ring

end DiskIntegral

namespace DiskIntegral
namespace Fixed

def units : ℕ := 1000000000
structure Band where
  lo : ℕ
  hi : ℕ

def Band.Covers (a : Band) (x : ℝ) : Prop := a.lo ≤ (units:ℝ)*x ∧ (units:ℝ)*x ≤ a.hi

def exactNat (n : ℕ) : Band := ⟨units*n, units*n⟩
def plus (a b : Band) : Band := ⟨a.lo+b.lo, a.hi+b.hi⟩
def timesNat (n : ℕ) (a : Band) : Band := ⟨n*a.lo,n*a.hi⟩
def ratio (a : Band) (p d : ℕ) : Band := ⟨(a.lo*p)/d, (a.hi*p)/d+1⟩
def squareUpper (a : Band) (d : ℕ) := a.hi^2/(units*d)+1

theorem unit_pos : (0 : ℝ) < units := by norm_num [units]

theorem exactNat_ok (n : ℕ) : (exactNat n).Covers n := by simp [Band.Covers, exactNat]
theorem plus_ok {a b : Band} {x y : ℝ} (hx : a.Covers x) (hy : b.Covers y) :
    (plus a b).Covers (x+y) := by
  rcases hx with ⟨h₁,h₂⟩; rcases hy with ⟨h₃,h₄⟩
  simp only [Band.Covers, plus, Nat.cast_add, mul_add]
  exact ⟨add_le_add h₁ h₃, add_le_add h₂ h₄⟩
theorem timesNat_ok (n : ℕ) {a : Band} {x : ℝ} (hx : a.Covers x) :
    (timesNat n a).Covers (n*x) := by
  rcases hx with ⟨h₁,h₂⟩
  simp only [Band.Covers, timesNat, Nat.cast_mul, mul_left_comm (units:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left h₁ (by positivity), mul_le_mul_of_nonneg_left h₂ (by positivity)⟩

private theorem floor_low (a d : ℕ) : (a/d : ℕ)*(d:ℝ) ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a d

private theorem floor_high (a d : ℕ) (hd : 0 < d) : (a : ℝ) ≤ ((a/d : ℕ)+1 : ℝ)*d := by
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hd).le

theorem ratio_ok (p d : ℕ) (hd : 0 < d) {b : Band} {x : ℝ}
    (hx : b.Covers x) : (ratio b p d).Covers (x*p/d) := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  rcases hx with ⟨h₁,h₂⟩
  change ((b.lo*p/d : ℕ):ℝ) ≤ (units:ℝ)*(x*p/d) ∧ (units:ℝ)*(x*p/d) ≤ ((b.hi*p/d+1 : ℕ):ℝ)
  rw [← mul_div_assoc, ← mul_assoc]
  constructor
  · apply (le_div_iff₀ hdR).mpr
    have hl := floor_low (b.lo*p) d
    push_cast at hl
    exact hl.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  · apply (div_le_iff₀ hdR).mpr
    have hu := floor_high (b.hi*p) d hd
    push_cast at hu ⊢
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans hu

theorem squareUpper_ok {a : Band} {x : ℝ} (hx : a.Covers x) (hx₀ : 0 ≤ x)
    {d : ℕ} (hd : 0 < d) : (units:ℝ)*(x^2/d) ≤ squareUpper a d := by
  have hpos : 0 < units*d := Nat.mul_pos (by decide) hd
  have h := floor_high (a.hi^2) (units*d) hpos
  have hs := pow_le_pow_left₀ (mul_nonneg unit_pos.le hx₀) hx.2 2
  change (units:ℝ)*(x^2/d) ≤ ((a.hi^2/(units*d)+1 : ℕ):ℝ)
  push_cast at h ⊢
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hdR).mpr
  apply le_of_mul_le_mul_left _ unit_pos
  calc (units:ℝ)*((units:ℝ)*x^2) = ((units:ℝ)*x)^2 := by ring
       _ ≤ (a.hi:ℝ)^2 := hs
       _ ≤ _ := h.trans_eq (by ring)

end Fixed
end DiskIntegral

namespace DiskIntegral.Fixed

structure Bounds where
  half : Band
  geosum : Band
  major : Band
  massLo : ℕ
  energyHi : ℕ

def step (p d n : ℕ) (v : Bounds) : Bounds := Id.run do
  let a := if n=0 then ratio (exactNat 1) 1 2 else ratio v.half (2*n-1) (2*(n+1))
  let c := if n=0 then exactNat 1 else timesNat 4 a
  let e := plus c (ratio v.geosum p d)
  let b := plus e (ratio v.major p d)
  return ⟨a,e,b,v.massLo+b.lo,v.energyHi+(if 11≤n+1 then squareUpper b (2*(n+1)+1) else 0)⟩

def run (p d : ℕ) : ℕ → Bounds
  | 0 => ⟨exactNat 1,exactNat 1,exactNat 1,units,0⟩
  | n+1 => step p d n (run p d n)

end DiskIntegral.Fixed

namespace DiskIntegral
open Finset
noncomputable def numeratorMajor := realConv absHalf absHalf
noncomputable def filterMajor (q : ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), numeratorMajor i*q^(n-i)

theorem major_range (q : ℝ) (n : ℕ) : majorCoef q n =
    ∑ i ∈ range (n+1), numeratorMajor i*((n-i+1 : ℝ)*q^(n-i)) := by
  unfold majorCoef
  rw [realConv, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using hi
  simp [geoCoef, numeratorMajor, Nat.cast_sub hi']

theorem filter_step (q : ℝ) (n : ℕ) :
    filterMajor q (n+1) = numeratorMajor (n+1)+q*filterMajor q n := by
  unfold filterMajor
  rw [sum_range_succ, mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h : n+1-i = (n-i)+1 := by have := mem_range.mp hi; omega
  rw [h, pow_succ]
  ring

theorem major_step (q : ℝ) (n : ℕ) :
    majorCoef q (n+1) = filterMajor q (n+1)+q*majorCoef q n := by
  rw [major_range, major_range]
  unfold filterMajor
  rw [sum_range_succ, sum_range_succ (f := fun i => numeratorMajor i*q^(n+1-i)), mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_one, sub_self, zero_add, one_mul]
  rw [add_right_comm, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h : n+1-i = (n-i)+1 := by have := mem_range.mp hi; omega
  rw [h, pow_succ]
  ring

end DiskIntegral

namespace DiskIntegral
open Complex PowerSeries Finset

private theorem signed_half_succ (n : ℕ) :
    (halfCoef (n+1) : ℝ) * (-1 : ℝ)^(n+1) = -absHalf (n+1) := by
  induction n with
  | zero => norm_num [halfCoef, absHalf]
  | succ n ih =>
    rw [absHalf_succ _ (by omega), show halfCoef (n.succ+1) =
      halfCoef n.succ * (1/2 - n.succ) / (n.succ+1) from rfl]
    push_cast
    rw [pow_succ]
    have hn : (n:ℝ)+1+1 ≠ 0 := by positivity
    field_simp
    change (halfCoef n.succ : ℝ) * (-1:ℝ)^(n+1) = -absHalf (n+1) at ih
    rw [pow_succ] at ih
    linear_combination 2*(n+1-1/2 : ℝ)*ih

noncomputable def absSeries : PowerSeries ℂ := 2-radicalSeries 1

theorem coeff_absSeries (n : ℕ) : coeff n absSeries = (absHalf n : ℂ) := by
  rcases n with _|n
  · rw [absSeries, map_sub, coeff_radical]
    rw [show (2 : PowerSeries ℂ) = 1+1 by ring, map_add]
    norm_num [radicalCoef, absHalf, halfCoef]
  · rw [absSeries, map_sub, show (2 : PowerSeries ℂ) = 1+1 by ring, map_add, coeff_radical]
    simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, zero_add, zero_sub, radicalCoef,
      complex_halfCoef]
    have h := congrArg (fun a : ℝ => (a : ℂ)) (signed_half_succ n)
    push_cast at h
    linear_combination -h

theorem absSeries_sq : absSeries^2 = 4*absSeries-3-X := by
  dsimp only [absSeries]
  have h := radical_square (1 : ℂ)
  rw [map_one, one_mul] at h
  linear_combination h

theorem double_half_large (n : ℕ) :
    realConv absHalf absHalf (n+2) = 4*absHalf (n+2) := by
  apply Complex.ofReal_injective
  have h := congrArg (coeff (n+2)) absSeries_sq
  have h4 (f : PowerSeries ℂ) : coeff (n+2) (4*f) = 4*coeff (n+2) f := by
    rw [show (4 : PowerSeries ℂ) = 1+1+1+1 by ring]; simp [add_mul]; ring
  have h3 : coeff (n+2) (3 : PowerSeries ℂ) = 0 := by
    rw [show (3 : PowerSeries ℂ) = 1+1+1 by ring]; simp
  rw [pow_two, coeff_mul, map_sub, map_sub, h4, h3] at h
  simp only [coeff_absSeries] at h
  simpa [realConv, PowerSeries.coeff_X, show n+2 ≠ 1 by omega] using h

end DiskIntegral

namespace DiskIntegral.Fixed
open Finset

private theorem num_zero : numeratorMajor 0 = 1 := by
  norm_num [numeratorMajor, realConv, absHalf, halfCoef]
private theorem num_one : numeratorMajor 1 = 1 := by
  unfold numeratorMajor realConv
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ, absHalf, halfCoef]

private theorem next_half {a : Band} {n : ℕ} (ha : a.Covers (absHalf n)) :
    (if n=0 then ratio (exactNat 1) 1 2 else ratio a (2*n-1) (2*(n+1))).Covers (absHalf (n+1)) := by
  rcases n with _|n
  · simp only [if_true]
    convert ratio_ok 1 2 (by decide) (exactNat_ok 1) using 1
    norm_num [absHalf, halfCoef]
  · simp only [Nat.succ_ne_zero, if_false]
    convert ratio_ok (2*(n+1)-1) (2*(n+1+1)) (by omega) ha using 1
    rw [absHalf_succ _ (by omega)]
    rw [Nat.cast_sub (by omega : 1 ≤ 2*(n+1))]
    push_cast
    field_simp <;> ring

noncomputable def tailTerm (q : ℝ) (n : ℕ) :=
    if 11 ≤ n then (majorCoef q n)^2/(2*n+1 : ℝ) else 0

structure Sound (q : ℝ) (n : ℕ) (v : Bounds) : Prop where
  half : v.half.Covers (absHalf n)
  filt : v.geosum.Covers (filterMajor q n)
  full : v.major.Covers (majorCoef q n)
  mass : (v.massLo:ℝ) ≤ units*(∑ i ∈ range (n+1), majorCoef q i)
  energy : (units:ℝ)*(∑ i ∈ range (n+1), tailTerm q i) ≤ v.energyHi

theorem run_sound (p d : ℕ) (hd : 0 < d) (n : ℕ) : Sound (p/d) n (run p d n) := by
  let q : ℝ := p/d
  change Sound q n _
  induction n with
  | zero =>
    have hf : filterMajor q 0 = 1 := by simp [filterMajor, num_zero]
    have hb : majorCoef q 0 = 1 := by simp [major_range, num_zero]
    constructor
    · simpa [run, absHalf, halfCoef] using exactNat_ok 1
    · simpa [run, hf] using exactNat_ok 1
    · simpa [run, hb] using exactNat_ok 1
    · simp [run, hb]
    · simp [run, tailTerm]
  | succ n ih =>
    let v := run p d n
    let a := if n=0 then ratio (exactNat 1) 1 2 else ratio v.half (2*n-1) (2*(n+1))
    let c := if n=0 then exactNat 1 else timesNat 4 a
    let e := plus c (ratio v.geosum p d)
    let b := plus e (ratio v.major p d)
    have ha : a.Covers (absHalf (n+1)) := next_half ih.half
    have hc : c.Covers (numeratorMajor (n+1)) := by
      rcases n with _|n
      · simpa [c, num_one] using exactNat_ok 1
      · change (timesNat 4 a).Covers (realConv absHalf absHalf (n+2))
        rw [double_half_large]; exact timesNat_ok 4 ha
    have he : e.Covers (filterMajor q (n+1)) := by
      rw [filter_step]
      convert plus_ok hc (ratio_ok p d hd ih.filt) using 1 <;> dsimp [q] <;> ring
    have hb : b.Covers (majorCoef q (n+1)) := by
      rw [major_step]
      convert plus_ok he (ratio_ok p d hd ih.full) using 1 <;> dsimp [q] <;> ring
    constructor
    · exact ha
    · exact he
    · exact hb
    · change ((v.massLo+b.lo : ℕ):ℝ) ≤ _
      rw [sum_range_succ, mul_add, Nat.cast_add]
      exact add_le_add ih.mass hb.1
    · change _ ≤ ((v.energyHi+(if 11≤n+1 then squareUpper b (2*(n+1)+1) else 0) : ℕ):ℝ)
      rw [sum_range_succ, mul_add, Nat.cast_add]
      apply add_le_add ih.energy
      by_cases hn : 11 ≤ n+1
      · simp only [tailTerm, if_pos hn]
        have hx : 0 ≤ majorCoef q (n+1) := by
          apply nonneg_of_mul_nonneg_right _ unit_pos
          exact (Nat.cast_nonneg b.lo).trans hb.1
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
          (squareUpper_ok hb hx (d := 2*(n+1)+1) (by omega))
      · simp [tailTerm, hn]

end DiskIntegral.Fixed

namespace DiskIntegral.Fixed



set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_3_40 : (run 3 40 160).massLo = 4466473482 ∧ (run 3 40 160).energyHi = 264648 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem margin_3_40 :
    2*(355/113 : ℝ)*(685752361/651755520 - 3/25*(1/16)^2 +
    (264648:ℝ)/units + (4/(1-3/40)^2-(4466473482:ℝ)/units)^2/323) ≤ 330559/50000 := by
  norm_num [units]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_1_10 : (run 1 10 160).massLo = 4718015701 ∧ (run 1 10 160).energyHi = 299840 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem margin_1_10 :
    2*(355/113 : ℝ)*(685752361/651755520 - 3/25*(3/40)^2 +
    (299840:ℝ)/units + (4/(1-1/10)^2-(4718015701:ℝ)/units)^2/323) ≤ 330559/50000 := by
  norm_num [units]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_1_8 : (run 1 8 160).massLo = 4991421554 ∧ (run 1 8 160).energyHi = 341140 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem margin_1_8 :
    2*(355/113 : ℝ)*(685752361/651755520 - 3/25*(1/10)^2 +
    (341140:ℝ)/units + (4/(1-1/8)^2-(4991421554:ℝ)/units)^2/323) ≤ 330559/50000 := by
  norm_num [units]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_1_6 : (run 1 6 160).massLo = 5502949870 ∧ (run 1 6 160).energyHi = 427422 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem margin_1_6 :
    2*(355/113 : ℝ)*(685752361/651755520 - 3/25*(1/8)^2 +
    (427422:ℝ)/units + (4/(1-1/6)^2-(5502949870:ℝ)/units)^2/323) ≤ 330559/50000 := by
  norm_num [units]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_1_4 : (run 1 4 160).massLo = 6793498399 ∧ (run 1 4 160).energyHi = 702630 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem margin_1_4 :
    2*(355/113 : ℝ)*(685752361/651755520 - 3/25*(1/6)^2 +
    (702630:ℝ)/units + (4/(1-1/4)^2-(6793498399:ℝ)/units)^2/323) ≤ 330559/50000 := by
  norm_num [units]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_3_8 : (run 3 8 160).massLo = 9781864549 ∧ (run 3 8 160).energyHi = 1752707 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem margin_3_8 :
    2*(355/113 : ℝ)*(685752361/651755520 - 3/25*(1/4)^2 +
    (1752707:ℝ)/units + (4/(1-3/8)^2-(9781864549:ℝ)/units)^2/323) ≤ 330559/50000 := by
  norm_num [units]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_1_2 : (run 1 2 160).massLo = 15282333938 ∧ (run 1 2 160).energyHi = 6504193 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem margin_1_2 :
    2*(355/113 : ℝ)*(685752361/651755520 - 3/25*(3/8)^2 +
    (6504193:ℝ)/units + (4/(1-1/2)^2-(15282333938:ℝ)/units)^2/323) ≤ 330559/50000 := by
  norm_num [units]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem row_29_50 : (run 29 50 160).massLo = 21656138159 ∧ (run 29 50 160).energyHi = 22068577 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem margin_29_50 :
    2*(355/113 : ℝ)*(685752361/651755520 - 3/25*(1/2)^2 +
    (22068577:ℝ)/units + (4/(1-29/50)^2-(21656138159:ℝ)/units)^2/323) ≤ 330559/50000 := by
  norm_num [units]

end DiskIntegral.Fixed

namespace DiskIntegral
open Finset Fixed OMA.S_mo_365805

theorem middle_band (p d : ℕ) (hd : 0<d) {R a : ℝ} (s : ℝ)
    (ha : 0 ≤ a) (haR : a ≤ R) (hRq : R ≤ (p:ℝ)/d) (hqH : (p:ℝ)/d ≤ 29/50)
    {m e : ℕ} (hrow : (run p d 160).massLo = m ∧ (run p d 160).energyHi = e)
    (hmargin : 2*(355/113 : ℝ)*(685752361/651755520-3/25*a^2 +
        (e:ℝ)/units+(4/(1-(p:ℝ)/d)^2-(m:ℝ)/units)^2/323) ≤ 330559/50000) :
    G R s ≤ 330559/50000 := by
  let q : ℝ := p/d
  have hr := ha.trans haR
  have hqR : R ≤ q := hRq
  have hq : q < 1 := by change (p:ℝ)/d < 1; linarith
  have hR1 := hRq.trans hqH
  have hsq : R^2 ≤ 1 := by nlinarith [mul_self_le_mul_self hr hR1]
  let A := ∑ n ∈ range 11, ‖diskCoef R s n‖^2/(2*n+1 : ℝ)
  let B := ∑ n ∈ range 161, tailTerm q n
  let M := ∑ n ∈ range 161, majorCoef q n
  let S := 4/(1-q)^2
  have hs := run_sound p d hd 160
  have hm := hs.mass
  have he := hs.energy
  rw [hrow.1] at hm
  rw [hrow.2] at he
  change (m:ℝ) ≤ units*M at hm
  change (units:ℝ)*B ≤ e at he
  have hm' : (m:ℝ)/units ≤ M := (div_le_iff₀ unit_pos).mpr (by linarith)
  have he' : B ≤ (e:ℝ)/units := (le_div_iff₀ unit_pos).mpr (by linarith)
  have hcoef := diskCoef_le (R := R) s (by simpa [abs_of_nonneg hr] using hqR) hq.le
  have hM : M ≤ S := by
    have hmj := major_mass (hr.trans hqR) hq
    exact (hmj.1.sum_le_tsum _ (fun i _ => (norm_nonneg _).trans (hcoef i))).trans hmj.2
  have hrest := pow_le_pow_left₀ (sub_nonneg.mpr hM) (sub_le_sub_left hm' S) 2
  have hB : 0 ≤ B := by
    apply sum_nonneg
    intro i _
    unfold tailTerm
    split <;> positivity
  have hA := actual_prefix_ten s hr hR1
  change (1-R^2)*A ≤ _ at hA
  have hA' : (1-R^2)*A ≤ 685752361/651755520-3/25*a^2 := by
    apply hA.trans
    nlinarith [mul_self_le_mul_self ha haR, mul_nonneg (sq_nonneg (Real.cos s)) (sq_nonneg R)]
  have hraw := finite_disk_upper s hr hqR hq 11 161
  have hsplit := energy_split (fun n => ‖diskCoef R s n‖^2) (fun n => majorCoef q n ^2) 11 150
  rw [show 11+150 = 161 by decide] at hsplit
  rw [hsplit] at hraw
  change G R s ≤ 2*Real.pi*(1-R^2)*(A+B+(S-M)^2/(2*(161:ℝ)+1)) at hraw
  let P : ℝ := 685752361/651755520 - 3/25*a^2 + (e:ℝ)/units+(S-(m:ℝ)/units)^2/323
  have hP : 0 ≤ P := by
    dsimp only [P]
    have h1 : a^2 ≤ 1 := by nlinarith [mul_self_le_mul_self ha haR]
    have h2 : 0 ≤ (e:ℝ)/units := by positivity
    nlinarith [sq_nonneg (S-(m:ℝ)/units)]
  have hmain : (1-R^2)*(A+B+(S-M)^2/323) ≤ P := by
    have hle : (1-R^2)*(B+(S-M)^2/323) ≤ B+(S-M)^2/323 :=
      mul_le_of_le_one_left (by positivity) (by nlinarith [sq_nonneg R])
    dsimp only [P]
    linarith [show (1-R^2)*(A+B+(S-M)^2/323) =
      (1-R^2)*A+(1-R^2)*(B+(S-M)^2/323) by ring]
  calc G R s ≤ 2*Real.pi*((1-R^2)*(A+B+(S-M)^2/323)) := by convert hraw using 1 <;> ring
       _ ≤ 2*Real.pi*P := mul_le_mul_of_nonneg_left hmain (by positivity)
       _ ≤ 2*(355/113 : ℝ)*P := by apply mul_le_mul_of_nonneg_right _ hP; linarith [Real.pi_lt_d20]
       _ ≤ _ := hmargin

end DiskIntegral

namespace DiskIntegral
open Fixed OMA.S_mo_365805
theorem middle_radius {R : ℝ} (s : ℝ) (hL : 1/16 ≤ R) (hH : R ≤ 29/50) :
    G R s ≤ 330559/50000 := by
  by_cases hi0 : R ≤ 3/40
  · exact middle_band 3 40 (by decide) (a := 1/16) s (by norm_num) hL (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hi0) (by norm_num) row_3_40 (by simpa only [Nat.cast_one, Nat.cast_ofNat] using margin_3_40)
  by_cases hi1 : R ≤ 1/10
  · exact middle_band 1 10 (by decide) (a := 3/40) s (by norm_num) (le_of_lt (lt_of_not_ge hi0)) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hi1) (by norm_num) row_1_10 (by simpa only [Nat.cast_one, Nat.cast_ofNat] using margin_1_10)
  by_cases hi2 : R ≤ 1/8
  · exact middle_band 1 8 (by decide) (a := 1/10) s (by norm_num) (le_of_lt (lt_of_not_ge hi1)) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hi2) (by norm_num) row_1_8 (by simpa only [Nat.cast_one, Nat.cast_ofNat] using margin_1_8)
  by_cases hi3 : R ≤ 1/6
  · exact middle_band 1 6 (by decide) (a := 1/8) s (by norm_num) (le_of_lt (lt_of_not_ge hi2)) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hi3) (by norm_num) row_1_6 (by simpa only [Nat.cast_one, Nat.cast_ofNat] using margin_1_6)
  by_cases hi4 : R ≤ 1/4
  · exact middle_band 1 4 (by decide) (a := 1/6) s (by norm_num) (le_of_lt (lt_of_not_ge hi3)) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hi4) (by norm_num) row_1_4 (by simpa only [Nat.cast_one, Nat.cast_ofNat] using margin_1_4)
  by_cases hi5 : R ≤ 3/8
  · exact middle_band 3 8 (by decide) (a := 1/4) s (by norm_num) (le_of_lt (lt_of_not_ge hi4)) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hi5) (by norm_num) row_3_8 (by simpa only [Nat.cast_one, Nat.cast_ofNat] using margin_3_8)
  by_cases hi6 : R ≤ 1/2
  · exact middle_band 1 2 (by decide) (a := 3/8) s (by norm_num) (le_of_lt (lt_of_not_ge hi5)) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hi6) (by norm_num) row_1_2 (by simpa only [Nat.cast_one, Nat.cast_ofNat] using margin_1_2)
  exact middle_band 29 50 (by decide) (a := 1/2) s (by norm_num) (le_of_lt (lt_of_not_ge hi6)) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hH) (by norm_num) row_29_50 (by simpa only [Nat.cast_one, Nat.cast_ofNat] using margin_29_50)
end DiskIntegral

namespace DiskIntegral
noncomputable def outerM5 (x : ℝ) := (1/1)*x^0 + (-1/4)*x^1 + (-3/64)*x^2 + (-5/256)*x^3 + (-175/16384)*x^4 + (-441/65536)*x^5
noncomputable def outerJ5 (x : ℝ) := (6/5)*x^0 + (11/420)*x^1 + (83/2016)*x^2 + (1385/50688)*x^3 + (66535/3514368)*x^4 + (35525/212992)*x^5

theorem outer_product_five {x : ℝ} (hl : 841/2500 ≤ x) (hh : x ≤ 1) :
    outerM5 x * outerJ5 x + 45/100000 ≤ (1+1/20+1/576 : ℝ)^2 := by
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_nonneg.mpr hh
  have h : (1+1/20+1/576 : ℝ)^2 - (outerM5 x*outerJ5 x + 45/100000) =
      (34444200515615262246628371734368258979825/280599405454562945784514278691627386280083456)*(x-841/2500)^0*(1-x)^10 + (198876443759826432890960620653198991930315625/17537462840910184111532142418226711642505216)*(x-841/2500)^1*(1-x)^9 + (28284571566227326483720824659268647587890625/278372426046193398595748292352804946706432)*(x-841/2500)^2*(1-x)^8 + (201997281336307335033094235686153076171875/501873364265973675352911584770681995264)*(x-841/2500)^3*(1-x)^7 + (24089594901966038840700703108266510009765625/26097414941830631118351402408075463753728)*(x-841/2500)^4*(1-x)^6 + (732413217492079321512912737941741943359375/543696144621471481632320883501572161536)*(x-841/2500)^5*(1-x)^5 + (2109556408283873982761343657970428466796875/1631088433864414444896962650504716484608)*(x-841/2500)^6*(1-x)^4 + (72624150913922708438254892826080322265625/89200148726960164955302644949476682752)*(x-841/2500)^7*(1-x)^3 + (11819706802884144433774054050445556640625/36594932811060580494483136389528895488)*(x-841/2500)^8*(1-x)^2 + (254107992268321686424314975738525390625/3475330469881564868388414738291299328)*(x-841/2500)^9*(1-x)^1 + (1928717197777586989104747772216796875/267333113067812682183724210637792256)*(x-841/2500)^10*(1-x)^0 := by unfold outerM5 outerJ5; ring
  apply sub_nonneg.mp
  rw [h]
  positivity
end DiskIntegral

namespace DiskIntegral
open Finset

noncomputable def outerMTerm : ℕ → ℝ
  | 0 => 1
  | n+1 => outerMTerm n * (1-1/(4*(n+1 : ℝ)^2))
noncomputable def outerJTerm (n : ℕ) := outerMTerm n *
  (2*(20*(n:ℝ)^2+56*n+27)/(9*(n+1)*(2*n+5)))

theorem outer_m_decay (n : ℕ) : 0 ≤ outerMTerm n ∧ outerMTerm (n+1) ≤ outerMTerm n := by
  have hstep (i : ℕ) : 0 ≤ 1-1/(4*(i+1 : ℝ)^2) ∧ 1-1/(4*(i+1 : ℝ)^2) ≤ 1 := by
    constructor
    · rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i:ℝ)]
    · have h : 0 ≤ 1/(4*(i+1 : ℝ)^2) := by positivity
      linarith
  have hpos : ∀ i, 0 ≤ outerMTerm i := by
    intro i
    induction i with
    | zero => norm_num [outerMTerm]
    | succ i ih => exact mul_nonneg ih (hstep i).1
  exact ⟨hpos n, mul_le_of_le_one_right (hpos n) (hstep n).2⟩

theorem outer_tail_caps {n : ℕ} (hn : 5 ≤ n) :
    outerMTerm n ≤ outerMTerm 5 ∧ outerJTerm n ≤ (20/9)*outerMTerm 5 := by
  have hm := (antitone_nat_of_succ_le (fun i => (outer_m_decay i).2)) hn
  refine ⟨hm, ?_⟩
  have hr : 2*(20*(n:ℝ)^2+56*n+27)/(9*(n+1)*(2*n+5)) ≤ 20/9 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  change outerMTerm n*_ ≤ _
  calc _ ≤ outerMTerm n*(20/9) := mul_le_mul_of_nonneg_left hr (outer_m_decay n).1
       _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem abel_cap (v : ℕ → ℝ) {x K : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hv : Summable (fun n => v n*x^n)) (hK : ∀ i, 5 ≤ i → v i ≤ K) :
    (1-x)*(∑' n, v n*x^n) ≤ (1-x)*(∑ n ∈ range 5, v n*x^n)+K*x^5 := by
  have hgeom := hasSum_geometric_of_lt_one hx hx1
  have ht : Summable (fun i : ℕ => v (i+5)*x^(i+5)) := (summable_nat_add_iff 5).mpr hv
  have hupper := hgeom.mul_left (K*x^5)
  have hle : (∑' i : ℕ, v (i+5)*x^(i+5)) ≤ (K*x^5)*(1-x)⁻¹ := by
    rw [← hupper.tsum_eq]
    apply Summable.tsum_le_tsum _ ht hupper.summable
    intro i
    calc _ ≤ K*x^(i+5) := mul_le_mul_of_nonneg_right (hK _ (by omega)) (pow_nonneg hx _)
         _ = _ := by rw [pow_add]; ring
  rw [← hv.sum_add_tsum_nat_add 5, mul_add]
  apply add_le_add_right
  calc _ ≤ (1-x)*((K*x^5)*(1-x)⁻¹) := mul_le_mul_of_nonneg_left hle (by linarith)
       _ = _ := by field_simp [show 1-x ≠ 0 by linarith]

theorem outer_abel_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hm : Summable (fun n => outerMTerm n*x^n)) (hj : Summable (fun n => outerJTerm n*x^n)) :
    (1-x)*(∑' n, outerMTerm n*x^n) ≤ outerM5 x ∧
    (1-x)*(∑' n, outerJTerm n*x^n) ≤ outerJ5 x := by
  constructor
  · apply (abel_cap _ hx hx1 hm (fun _ hi => (outer_tail_caps hi).1)).trans_eq
    norm_num [sum_range_succ, outerMTerm, outerM5]
    ring
  · apply (abel_cap _ hx hx1 hj (fun _ hi => (outer_tail_caps hi).2)).trans_eq
    norm_num [sum_range_succ, outerMTerm, outerJTerm, outerJ5]
    ring

end DiskIntegral

namespace DiskIntegral

-- For degree n, w is the normalized central binomial coefficient. The three
-- adjacent coefficients of (1-u)^(-5/2) have the following rational forms.
noncomputable def prevP (n w : ℝ) := 2*n*(2*n+1)*w/3
noncomputable def currP (n w : ℝ) := (2*n+1)*(2*n+3)*w/3
noncomputable def nextP (n w : ℝ) := currP n w*(2*n+5)/(2*(n+1))

-- t is cos(2s). The n-th coefficient collects contributions from the
-- squared norms of angular modes n, n+1 and n+2 before summing radially.
noncomputable def angularJCoef (n w t : ℝ) : ℝ :=
  ((currP n w-prevP n w)^2+(prevP n w)^2-2*t*(currP n w-prevP n w)*prevP n w)/(2*n+1)
  + 2*prevP n w*(-currP n w+t*(nextP n w-currP n w))/(2*n+3)
  + (currP n w)^2/(2*n+5)

theorem angularJCoef_identity {n : ℝ} (hn : 0 ≤ n) (w t : ℝ) :
    angularJCoef n w t = (2*n+1)*w^2 *
      (2*(20*n^2+56*n+27)/(9*(n+1)*(2*n+5)) - (1+t)*2*n/(3*(n+1))) := by
  unfold angularJCoef prevP nextP currP
  field_simp <;> ring

theorem angularJCoef_le {n t : ℝ} (hn : 0 ≤ n) (ht : -1 ≤ t) (w : ℝ) :
    angularJCoef n w t ≤ (2*n+1)*w^2*(2*(20*n^2+56*n+27)/(9*(n+1)*(2*n+5))) := by
  rw [angularJCoef_identity hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : 0 ≤ (1+t)*2*n/(3*(n+1)) := by
    have : 0 ≤ 1+t := by linarith
    positivity
  linarith

end DiskIntegral

namespace DiskIntegral
noncomputable def wallisW : ℕ → ℝ
  | 0 => 1
  | n+1 => wallisW n*((2*n+1)/(2*(n+1)) : ℝ)

theorem m_eq_wallis (n : ℕ) : outerMTerm n = (2*n+1 : ℝ)*(wallisW n)^2 := by
  induction n with
  | zero => norm_num [outerMTerm, wallisW]
  | succ n ih =>
    rw [outerMTerm, wallisW, ih]
    push_cast
    field_simp <;> ring

noncomputable def riseCoef (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => riseCoef a n * (a+n)/(n+1)

theorem signed_choose (a : ℝ) (n : ℕ) :
    Ring.choose (-(a:ℂ)) n * (-1)^n = (riseCoef a n : ℂ) := by
  induction n with
  | zero => simp [riseCoef]
  | succ n ih =>
    have h := Ring.choose_smul_choose (-(a:ℂ)) (Nat.le_succ n)
    simp only [Nat.choose_succ_self_right, show n.succ - n = 1 by omega, Ring.choose_one_right,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    rw [riseCoef, pow_succ]
    push_cast
    apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero n)).mpr
    linear_combination -(-1 : ℂ)^n*h - ((a : ℂ)+n)*(-ih)

theorem inv_fraction_eval {w : ℂ} (hw : ‖w‖ < 1) (a : ℝ) :
    HasSum (fun n : ℕ => (riseCoef a n : ℂ)*w^n) ((1-w)^(-(a:ℂ))) := by
  have h := binomial_sum (w := -w) (by simpa using hw) (-(a:ℂ))
  rw [← sub_eq_add_neg] at h
  apply h.congr_fun
  intro n
  rw [← signed_choose, mul_assoc, ← mul_pow, neg_one_mul]

theorem rise_three (n : ℕ) : riseCoef (3/2) n = (2*n+1 : ℝ)*wallisW n := by
  induction n with
  | zero => norm_num [riseCoef, wallisW]
  | succ n ih =>
    rw [riseCoef, wallisW, ih]
    push_cast
    field_simp <;> ring

theorem rise_five (n : ℕ) : riseCoef (5/2) n = currP n (wallisW n) := by
  induction n with
  | zero => norm_num [riseCoef, wallisW, currP]
  | succ n ih =>
    rw [riseCoef, wallisW, ih]
    unfold currP
    push_cast
    field_simp <;> ring

end DiskIntegral

namespace DiskIntegral

theorem outer_weight_pointwise (p : ℝ) {d : ℝ} (hd : 0 < d) :
    p/d^4 ≤ ((29/25)/d^3 + (25/29)*p^2/d^5)/2 := by
  apply (le_div_iff₀ (by norm_num)).mpr
  apply (mul_le_mul_iff_of_pos_right (show 0 < d^5 by positivity)).mp
  field_simp [hd.ne']
  nlinarith [sq_nonneg (29*d-25*p)]

theorem outer_weight_bound {x : ℝ} (hl : 841/2500 ≤ x) (hh : x ≤ 1) :
    ((29/25)*outerM5 x + (25/29)*outerJ5 x)/2 + 1/5000 ≤ (1+1/20+1/576 : ℝ) := by
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_nonneg.mpr hh
  have h : (1+1/20+1/576 : ℝ) - (((29/25)*outerM5 x+(25/29)*outerJ5 x)/2 + 1/5000) =
      (100110479571471057005747/1536945295341622511458713600)*(x-841/2500)^0*(1-x)^5 + (10725026002686426914330875/15369452953416225114587136)*(x-841/2500)^1*(1-x)^4 + (5241417065158227784609375/1921181619177028139323392)*(x-841/2500)^2*(1-x)^3 + (1833141712499190888671875/480295404794257034830848)*(x-841/2500)^3*(1-x)^2 + (495750281609075927734375/240147702397128517415424)*(x-841/2500)^4*(1-x)^1 + (12603934173583984375/59976948650631497856)*(x-841/2500)^5*(1-x)^0 := by unfold outerM5 outerJ5; ring
  apply sub_nonneg.mp
  rw [h]
  positivity

end DiskIntegral

namespace DiskIntegral
open OMA.S_mo_365805 Complex

noncomputable def outerNum (w v : ℂ) (R : ℝ) := 1 - R*(1+w^2)*v + w^2*v^2

theorem phase_twice_cos (s : ℝ) : 2*(Real.cos s : ℂ)*phase s = 1+(phase s)^2 := by
  have hstar : star (phase s)*phase s = 1 := by
    rw [Complex.star_def, Complex.conj_mul', phase_norm]; norm_num
  have hadd : star (phase s)+phase s = 2*(Real.cos s : ℂ) := by
    apply Complex.ext <;> simp [phase, Complex.star_def, Complex.exp_re, Complex.exp_im, ← Complex.ofReal_cos] <;> ring
  rw [← hadd]
  linear_combination hstar

theorem outer_integrand {R r : ℝ} (s a : ℝ) (hR : 0 ≤ R) (hR1 : R < 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    let v := (r:ℂ)*phase a
    let P := ‖outerNum (phase s) v R‖
    let d := ‖1-(R:ℂ)*v‖
    A R s r a ≤ ((29/25)/d^3 + (25/29)*P^2/d^5)/2 := by
  dsimp only
  let v := (r:ℂ)*phase a
  have hn : (1-2*(R*Real.cos s : ℝ)*((r:ℂ)*phase (a+s))+((r:ℂ)*phase (a+s))^2 : ℂ) =
      outerNum (phase s) v R := by
    rw [phase_add]
    dsimp only [outerNum,v]
    simp only [Complex.ofReal_mul]
    linear_combination -(R:ℂ)*r*phase a*(phase_twice_cos s)
  have hz : (R:ℂ)*phase (-s)*((r:ℂ)*phase (a+s)) = (R:ℂ)*v := by
    have he : phase (-s)*phase (a+s) = phase a := by rw [← phase_add]; congr 1 <;> ring
    dsimp [v]
    linear_combination (R:ℂ)*r*he
  have hrv : ‖(R:ℂ)*v‖ < 1 := by
    simp only [v, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, abs_of_nonneg hR]
    exact (mul_le_of_le_one_right hR hr1).trans_lt hR1
  have hd : 0 < ‖1-(R:ℂ)*v‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := sub_eq_zero.mp h
    rw [← he, norm_one] at hrv
    exact lt_irrefl _ hrv
  rw [A, polar_kernel, hn, hz, norm_div, norm_pow]
  exact outer_weight_pointwise _ hd

end DiskIntegral

namespace DiskIntegral
open Complex Finset

noncomputable def denFunc (a R : ℝ) (v : ℂ) := (1-(R:ℂ)*v)^(-(a:ℂ))
noncomputable def denCoef (a R : ℝ) (n : ℕ) : ℂ := (riseCoef a n : ℂ)*(R:ℂ)^n
noncomputable def shiftCoef (b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => b n

theorem den_eval {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (a : ℝ) (v : ℂ) (hv : ‖v‖ ≤ 1) :
    HasSum (fun n : ℕ => denCoef a R n*v^n) (denFunc a R v) := by
  have h : ‖(R:ℂ)*v‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
    exact (mul_le_of_le_one_right hR hv).trans_lt hR1
  simpa only [denCoef, denFunc, mul_pow, mul_assoc] using inv_fraction_eval h a

theorem shift_eval {b : ℕ → ℂ} {v B : ℂ} (hb : HasSum (fun n => b n*v^n) B) :
    HasSum (fun n => shiftCoef b n*v^n) (v*B) := by
  have ht : HasSum (fun n => shiftCoef b (n+1)*v^(n+1)) (v*B) := by
    apply (hb.mul_left v).congr_fun
    intro n
    rw [shiftCoef, pow_succ]
    ring
  have hs := (summable_nat_add_iff (f := fun n => shiftCoef b n*v^n) 1).mp ht.summable
  have hv : (∑' n, shiftCoef b n*v^n) = v*B := by
    rw [← hs.sum_add_tsum_nat_add 1, ht.tsum_eq]
    simp [shiftCoef]
  rw [← hv]
  exact hs.hasSum

noncomputable def jCoef (R : ℝ) (w : ℂ) (n : ℕ) :=
    denCoef (5/2) R n - (R:ℂ)*(1+w^2)*shiftCoef (denCoef (5/2) R) n +
    w^2*shiftCoef (shiftCoef (denCoef (5/2) R)) n

theorem j_eval {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (w v : ℂ) (hv : ‖v‖ ≤ 1) :
    HasSum (fun n : ℕ => jCoef R w n*v^n) (outerNum w v R*denFunc (5/2) R v) := by
  have h := den_eval hR hR1 (5/2) v hv
  have h₁ := shift_eval h
  have h₂ := shift_eval h₁
  have hs := (h.sub (h₁.mul_left ((R:ℂ)*(1+w^2)))).add (h₂.mul_left (w^2))
  rw [show outerNum w v R*denFunc (5/2) R v = denFunc (5/2) R v - (R:ℂ)*(1+w^2)*(v*denFunc (5/2) R v) + w^2*(v*(v*denFunc (5/2) R v)) by unfold outerNum; ring]
  apply hs.congr_fun
  intro n
  dsimp only [jCoef]
  ring

theorem den_norm_three (w : ℂ) : ‖w^(-(3/2 : ℂ))‖^2 = 1/‖w‖^3 := by
  rw [← norm_pow, ← Complex.cpow_mul_nat]
  norm_num [Complex.cpow_neg]

theorem den_norm_five (w : ℂ) : ‖w^(-(5/2 : ℂ))‖^2 = 1/‖w‖^5 := by
  rw [← norm_pow, ← Complex.cpow_mul_nat]
  norm_num [Complex.cpow_neg]

end DiskIntegral

namespace DiskIntegral
open Complex MeasureTheory Set

noncomputable def polarMean (f : ℂ → ℂ) (r : ℝ) :=
  (2*Real.pi)⁻¹ * ∫ a in 0..2*Real.pi, ‖f ((r:ℂ)*phase a)‖^2

theorem radial_parseval (b : ℕ → ℂ) (f : ℂ → ℂ)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n : ℕ => b n*z^n) (f z))
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    HasSum (fun n : ℕ => ‖b n‖^2*r^(2*n)) (polarMean f r) := by
  let c (n : ℕ) := b n*(r:ℂ)^n
  have hnorm : ‖(r:ℂ)‖ = r := by simp [abs_of_nonneg hr]
  have hc : Summable (fun n => ‖c n‖) := (hb r (hnorm.trans_le hr1)).summable.norm
  have ha (a : ℝ) : HasSum (fun n : ℕ => c n*Complex.exp ((n:ℂ)*((a:ℂ)*I))) (f ((r:ℂ)*phase a)) := by
    have hh := hb ((r:ℂ)*phase a) (by rw [norm_mul, hnorm, phase_norm, mul_one]; exact hr1)
    apply hh.congr_fun
    intro n
    simp only [c, phase, Complex.exp_nat_mul, mul_pow, mul_assoc]
  have he := angular_energy (fun n : ℕ => (n:ℤ)) Nat.cast_injective c hc (fun a => f ((r:ℂ)*phase a))
    (by intro a; simpa using ha a)
  apply he.congr_fun
  intro n
  rw [show c n = b n*(r:ℂ)^n from rfl, norm_mul, norm_pow, hnorm, mul_pow, ← pow_mul, Nat.mul_comm n 2]

theorem disk_moment (b : ℕ → ℂ) (f : ℂ → ℂ)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n : ℕ => b n*z^n) (f z)) :
    HasSum (fun n : ℕ => ‖b n‖^2/(2*n+1 : ℝ)) (∫ r in (0:ℝ)..1, polarMean f r) := by
  have hsum : Summable (fun n : ℕ => ‖b n‖^2) := by
    simpa using (radial_parseval b f hb (r := 1) (by norm_num) le_rfl).summable
  let c (r : ℝ) := max 0 (min 1 r)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hc₀ r : 0 ≤ c r := le_max_left _ _
  have hc₁ r : c r ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  let v (n : ℕ) (r : ℝ) := ‖b n‖^2*(c r)^(2*n)
  have hcont : Continuous (fun r => ∑' n, v n r) := by
    apply continuous_tsum (fun n => by dsimp [v]; fun_prop) hsum
    intro n r
    have h : (c r)^(2*n) ≤ 1 := pow_le_one₀ (hc₀ r) (hc₁ r)
    rw [Real.norm_of_nonneg (show 0 ≤ v n r by dsimp [v]; exact mul_nonneg (sq_nonneg _) (pow_nonneg (hc₀ r) _))]
    exact mul_le_of_le_one_right (sq_nonneg _) h
  have hF : IntegrableOn (polarMean f) (Ioo 0 1) := by
    apply ((hcont.integrableOn_Icc (μ := volume) (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
    intro r hr
    dsimp only [v]
    rw [show c r = r by simp [c, min_eq_right hr.2.le, max_eq_right hr.1.le]]
    exact (radial_parseval b f hb hr.1.le hr.2.le).tsum_eq
  have h := integrate_radial_powers (fun n => 2*n) (fun n => ‖b n‖^2) (fun n => sq_nonneg _)
    (polarMean f) hF (fun r hr => radial_parseval b f hb hr.1.le hr.2.le)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end DiskIntegral

namespace DiskIntegral
open Complex

theorem den_moment_term (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ‖denCoef (3/2) R n‖^2/(2*n+1 : ℝ) = outerMTerm n*(R^2)^n := by
  simp only [denCoef, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    abs_of_nonneg hR, rise_three, m_eq_wallis]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  field_simp <;> ring

theorem outer_m_moment {R : ℝ} (hr : 0 ≤ R) (hr1 : R < 1) :
    HasSum (fun n : ℕ => outerMTerm n*(R^2)^n)
      (∫ r in (0:ℝ)..1, polarMean (denFunc (3/2) R) r) := by
  simpa only [den_moment_term _ hr] using disk_moment _ _ (den_eval hr hr1 (3/2))

theorem abs_m5_bound {R : ℝ} (hr : 0 ≤ R) (hr1 : R < 1) :
    (1-R^2)*(∫ r in (0:ℝ)..1, polarMean (denFunc (3/2) R) r) ≤ outerM5 (R^2) := by
  have h := outer_m_moment hr hr1
  rw [← h.tsum_eq]
  have hx : R^2 < 1 := by nlinarith [mul_pos (show 0 < 1-R by linarith) (show 0 < 1+R by linarith)]
  apply (abel_cap _ (sq_nonneg _) hx h.summable
    (fun _ hi => (outer_tail_caps hi).1)).trans_eq
  norm_num [Finset.sum_range_succ, outerMTerm, outerM5]
  ring

end DiskIntegral

namespace DiskIntegral
open MeasureTheory Set OMA.S_mo_365805

noncomputable def rectMean (F : ℝ × ℝ → ℝ) :=
    ∫ r in (0:ℝ)..1, ∫ a in (0:ℝ)..(2*Real.pi), F (r,a)

private theorem line_weight {a b c d : ℝ} (hab : a ≤ b) (f g h : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hpt : ∀ x ∈ Icc a b, f x ≤ c*g x+d*h x) :
    (∫ x in a..b, f x) ≤ c*(∫ x in a..b, g x)+d*(∫ x in a..b, h x) := by
  have hg' : IntervalIntegrable (fun x => c*g x) volume a b :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hh' : IntervalIntegrable (fun x => d*h x) volume a b :=
    (continuous_const.mul hh).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _) (hg'.add hh') hpt
  rwa [intervalIntegral.integral_add hg' hh', intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi

theorem rect_weight (F M J : ℝ × ℝ → ℝ) (c d : ℝ) (hF : Continuous F)
    (hM : Continuous M) (hJ : Continuous J) (h : ∀ r ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc 0 (2*Real.pi),
      F (r,a) ≤ c*M (r,a)+d*J (r,a)) : rectMean F ≤ c*rectMean M+d*rectMean J := by
  have houter (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun r => ∫ a in (0:ℝ)..(2*Real.pi), f (r,a)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun r a : ℝ => f (r,a)) hf _ _
  apply line_weight (by norm_num) _ _ _ (houter _ hF) (houter _ hM) (houter _ hJ)
  intro r hr
  exact line_weight (by positivity) _ _ _ (hF.comp (continuous_const.prodMk continuous_id))
    (hM.comp (continuous_const.prodMk continuous_id)) (hJ.comp (continuous_const.prodMk continuous_id)) (h r hr)

private noncomputable def clip (r : ℝ) := max 0 (min 1 r)
private theorem clip_eq {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : clip r = r := by
  simp [clip, min_eq_right hr.2, max_eq_right hr.1]

private theorem rect_norm (F : ℝ × ℝ → ℝ) (g : ℂ → ℂ)
    (h : ∀ r ∈ Icc (0:ℝ) 1, ∀ a, F (r,a) = ‖g ((r:ℂ)*phase a)‖^2) :
    rectMean F = (2*Real.pi)*(∫ r in (0:ℝ)..1, polarMean g r) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le (by norm_num)] at hr
  unfold polarMean
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2*Real.pi ≠ 0), one_mul]
  apply intervalIntegral.integral_congr
  intro a _
  exact h r hr a

theorem outer_integral_weight {R : ℝ} (hr : 0 ≤ R) (h1 : R < 1) (s : ℝ) :
    G R s ≤ 2*Real.pi*((29/25)*((1-R^2)*(∫ r in (0:ℝ)..1, polarMean (denFunc (3/2) R) r))+
      (25/29)*((1-R^2)*(∫ r in (0:ℝ)..1, polarMean (fun v => outerNum (phase s) v R*denFunc (5/2) R v) r)))/2 := by
  let v (p : ℝ × ℝ) := (clip p.1:ℂ)*phase p.2
  let D (p : ℝ × ℝ) := ‖1-(R:ℂ)*v p‖
  let F (p : ℝ × ℝ) := A R s (clip p.1) p.2
  let M (p : ℝ × ℝ) := 1/(D p)^3
  let J (p : ℝ × ℝ) := ‖outerNum (phase s) (v p) R‖^2/(D p)^5
  have hclip (r : ℝ) : 0 ≤ clip r ∧ clip r ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hv : Continuous v := by dsimp [v,clip,phase]; fun_prop
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hd (p : ℝ × ℝ) : 0 < D p := by
    apply norm_pos_iff.mpr
    intro h
    have hlt : ‖(R:ℂ)*v p‖ < 1 := by
      simp only [v, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
        abs_of_nonneg (hclip p.1).1]
      exact (mul_le_of_le_one_right hr (hclip _).2).trans_lt h1
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hF : Continuous F := by
    have hden (p : ℝ × ℝ) : 0 < 1+(clip p.1)^2*R^2-2*(clip p.1)*R*Real.cos p.2 := by
      have hmul := mul_le_of_le_one_left hr (hclip p.1).2
      have hc : 0 ≤ 2*clip p.1*R := by have := (hclip p.1).1; positivity
      have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one p.2) hc
      nlinarith [sq_pos_of_pos (show 0 < 1-clip p.1*R by linarith)]
    dsimp only [F,A]
    apply Continuous.div
    · dsimp [clip]; fun_prop
    · dsimp [clip]; fun_prop
    · exact fun p => pow_ne_zero _ (hden p).ne'
  have hM : Continuous M := continuous_const.div (hD.pow 3) (fun p => pow_ne_zero _ (hd p).ne')
  have hJ : Continuous J := by
    apply Continuous.div _ (hD.pow 5) (fun p => pow_ne_zero _ (hd p).ne')
    dsimp [outerNum]; fun_prop
  have hup := rect_weight F M J (29/50) (25/58) hF hM hJ (by
    intro r h a _
    have hh := outer_integrand s a hr h1 (hclip r).1 (hclip r).2
    dsimp only [F,M,J,D,v]
    exact hh.trans_eq (by ring))
  have hMval := rect_norm M (denFunc (3/2) R) (by
    intro r h a
    dsimp [M,D,v,denFunc]
    rw [clip_eq h]
    push_cast
    rw [den_norm_three])
  have hJval := rect_norm J (fun v => outerNum (phase s) v R*denFunc (5/2) R v) (by
    intro r h a
    dsimp [J,D,v,denFunc]
    rw [clip_eq h]
    push_cast
    rw [norm_mul,mul_pow,den_norm_five]
    ring)
  have hFeq : G R s = (1-R^2)*rectMean F := by
    unfold G rectMean
    congr 1
    apply intervalIntegral.integral_congr
    intro r h
    rw [Set.uIcc_of_le (by norm_num)] at h
    simp only [F,clip_eq h]
  rw [hFeq]
  rw [hMval,hJval] at hup
  have hpos : 0 ≤ 1-R^2 := by nlinarith [mul_pos (show 0 < 1-R by linarith) (show 0 < 1+R by linarith)]
  exact (mul_le_mul_of_nonneg_left hup hpos).trans_eq (by ring)

end DiskIntegral

namespace DiskIntegral
open Complex

noncomputable def pFive (n : ℕ) := riseCoef (5/2) n
noncomputable def prevFive : ℕ → ℝ
  | 0 => 0
  | n+1 => pFive n

noncomputable def jBase (t x : ℝ) (n : ℕ) :=
  ((pFive n-prevFive n)^2+(prevFive n)^2-2*t*(pFive n-prevFive n)*prevFive n)/(2*n+1 : ℝ)*x^n
noncomputable def jCross (t x : ℝ) (n : ℕ) :=
  2*prevFive n*(-pFive n+t*(pFive (n+1)-pFive n))/(2*n+3 : ℝ)*x^n
noncomputable def jLast (x : ℝ) (n : ℕ) := (pFive n)^2/(2*n+5 : ℝ)*x^n
noncomputable def delay (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => v n

theorem unit_affine_norm (z : ℂ) (hz : ‖z‖=1) (u v : ℝ) :
    ‖(u:ℂ)+z*(v:ℂ)‖^2 = u^2+v^2+2*z.re*u*v := by
  have h : z.re*z.re+z.im*z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination v^2*h

theorem j_component_split {w : ℂ} (hw : ‖w‖=1) (R : ℝ) (n : ℕ) :
    ‖jCoef R w n‖^2/(2*n+1 : ℝ) = jBase (w^2).re (R^2) n +
      delay (jCross (w^2).re (R^2)) n + delay (delay (jLast (R^2))) n := by
  have hz : ‖w^2‖=1 := by rw [norm_pow, hw, one_pow]
  rcases n with _|(_|k)
  · norm_num [jCoef, denCoef, shiftCoef, jBase, pFive, riseCoef, prevFive, delay]
  · have hj : jCoef R w 1 = (((pFive 1-pFive 0)*R : ℝ):ℂ) + w^2*((-pFive 0*R : ℝ):ℂ) := by
      unfold jCoef denCoef pFive
      simp only [shiftCoef, pow_zero, pow_one, mul_one, mul_zero, add_zero]
      push_cast
      ring
    rw [hj, unit_affine_norm _ hz]
    simp only [delay, jCross, jBase, prevFive, pow_one, pow_zero, Nat.cast_one]
    ring
  · let u := (pFive (k+2)-pFive (k+1))*R^(k+2)
    let v := -pFive (k+1)*R^(k+2)+pFive k*R^k
    have hj : jCoef R w (k+2) = (u:ℂ)+w^2*(v:ℂ) := by
      dsimp only [u,v,jCoef,denCoef,shiftCoef,pFive]
      push_cast
      rw [pow_succ (R:ℂ) (k+1)]
      ring
    rw [hj, unit_affine_norm _ hz]
    dsimp only [u,v,jBase,jCross,jLast,delay,prevFive]
    push_cast
    simp only [pow_add, pow_one, pow_succ _ k, pow_mul, mul_pow]
    rw [show (R^2)^k=(R^k)^2 by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
    have hden : 2*((k:ℝ)+1)+3 = 2*(k+2)+1 := by ring
    have hden2 : 2*(k:ℝ)+5 = 2*(k+2)+1 := by ring
    rw [hden,hden2]
    ring

theorem prev_five_eq (n : ℕ) : prevFive n = prevP n (wallisW n) := by
  rcases n with _|n
  · norm_num [prevFive,prevP]
  · simp only [prevFive,pFive,rise_five,wallisW,prevP,currP,Nat.cast_succ]
    field_simp <;> ring

theorem next_five_eq (n : ℕ) : pFive (n+1) = nextP n (wallisW n) := by
  rw [pFive,riseCoef,rise_five]
  unfold nextP
  field_simp <;> ring

theorem grouped_j (x t : ℝ) (n : ℕ) :
    jBase t x n + jCross t x n + jLast x n = angularJCoef n (wallisW n) t*x^n := by
  unfold jBase jCross jLast angularJCoef
  rw [prev_five_eq,next_five_eq, pFive, rise_five]
  ring

end DiskIntegral

namespace DiskIntegral
open Complex

private theorem p_succ (n : ℕ) :
    pFive (n+1) = pFive n*((5/2+n)/(n+1) : ℝ) := by
  simp only [pFive,riseCoef]; ring

private theorem p_nonneg (n : ℕ) : 0 ≤ pFive n := by
  induction n with
  | zero => norm_num [pFive,riseCoef]
  | succ n ih => rw [p_succ]; positivity

private theorem p_bounds (n : ℕ) :
    0 ≤ prevFive n ∧ prevFive n ≤ pFive n ∧ pFive n ≤ pFive (n+1) ∧ pFive (n+1) ≤ 3*pFive n := by
  have h (n : ℕ) : 1 ≤ ((5/2+n)/(n+1) : ℝ) ∧ ((5/2+n)/(n+1) : ℝ) ≤ 3 := by
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmono (i : ℕ) : pFive i ≤ pFive (i+1) := by
    rw [p_succ]; simpa using mul_le_mul_of_nonneg_left (h i).1 (p_nonneg i)
  refine ⟨?_, ?_, hmono n, ?_⟩
  · cases n with
    | zero => exact le_rfl
    | succ n => exact p_nonneg n
  · cases n with
    | zero => exact p_nonneg 0
    | succ n => exact hmono n
  · rw [p_succ, mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (h n).2 (p_nonneg n)

theorem p_energy_summable {R : ℝ} (hr : 0 ≤ R) (hr1 : R < 1) :
    Summable (fun n : ℕ => (pFive n)^2*(R^2)^n) := by
  have h := (radial_parseval _ _ (den_eval hr hr1 (5/2)) (r := 1) (by norm_num) le_rfl).summable
  apply h.congr
  intro n
  simp only [denCoef, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    mul_pow, sq_abs, one_pow, mul_one, pFive, ← pow_mul, Nat.mul_comm n 2]

theorem shifted_parts_summable {x t : ℝ} (hx : 0 ≤ x) (ht : |t| ≤ 1)
    (hP : Summable (fun n : ℕ => (pFive n)^2*x^n)) :
    Summable (jCross t x) ∧ Summable (jLast x) := by
  constructor
  · apply Summable.of_norm_bounded (g := fun n : ℕ => 6*((pFive n)^2*x^n)) (hP.mul_left 6)
    intro n
    obtain ⟨hp0,hp,hup,h3⟩ := p_bounds n
    have hfac : abs (-pFive n + t*(pFive (n+1)-pFive n)) ≤ 3*pFive n := by
      apply (abs_add_le _ _).trans
      rw [abs_neg, abs_of_nonneg (p_nonneg n), abs_mul, abs_of_nonneg (sub_nonneg.mpr hup)]
      linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hup)]
    rw [Real.norm_eq_abs, jCross, abs_mul, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hx _),
      abs_of_nonneg (show 0 ≤ 2*prevFive n by positivity), abs_of_pos (by positivity : 0 < 2*(n:ℝ)+3)]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
    apply (div_le_iff₀ (by positivity)).mpr
    have hnum := mul_le_mul (show 2*prevFive n ≤ 2*pFive n by linarith) hfac (abs_nonneg _) (by have := p_nonneg n; positivity)
    nlinarith [mul_nonneg (sq_nonneg (pFive n)) (Nat.cast_nonneg (α := ℝ) n)]
  · apply Summable.of_norm_bounded hP
    intro n
    rw [Real.norm_eq_abs, jLast, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
    apply div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem delay_sum {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) : HasSum (delay f) a := by
  have ht : HasSum (fun n => delay f (n+1)) a := h
  have hs := (summable_nat_add_iff (f := delay f) 1).mp ht.summable
  have hh : ∑' n, delay f n = a := by
    rw [← hs.sum_add_tsum_nat_add 1, ht.tsum_eq]
    simp [delay]
  exact hh ▸ hs.hasSum

theorem j_moment {R : ℝ} (hr : 0 ≤ R) (hr1 : R < 1) {w : ℂ} (hw : ‖w‖=1) :
    HasSum (fun n : ℕ => angularJCoef n (wallisW n) (w^2).re * (R^2)^n)
      (∫ r in (0:ℝ)..1, polarMean (fun v => outerNum w v R*denFunc (5/2) R v) r) := by
  have htz : |(w^2).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (by rw [norm_pow,hw,one_pow])
  obtain ⟨hc,hl⟩ := shifted_parts_summable (sq_nonneg R) htz (p_energy_summable hr hr1)
  have h := disk_moment _ _ (j_eval hr hr1 w)
  have h' := (((h.sub (delay_sum hc.hasSum)).sub (delay_sum (delay_sum hl.hasSum))).add hc.hasSum).add hl.hasSum
  have hval (z a b : ℝ) : z-a-b+a+b=z := by ring
  rw [hval] at h'
  apply h'.congr_fun
  intro n
  rw [j_component_split hw, ← grouped_j]
  ring

end DiskIntegral

namespace DiskIntegral
open OMA.S_mo_365805 Complex Finset

theorem abs_j5_bound {R : ℝ} (hr : 0 ≤ R) (hr1 : R < 1) (s : ℝ) :
    (1-R^2)*(∫ r in (0:ℝ)..1, polarMean (fun v => outerNum (phase s) v R*denFunc (5/2) R v) r)
      ≤ outerJ5 (R^2) := by
  let t := ((phase s)^2).re
  have hm := j_moment hr hr1 (phase_norm s)
  have ht : -1 ≤ t := by
    have hnorm : ‖(phase s)^2‖ = 1 := by rw [norm_pow,phase_norm,one_pow]
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm.le)).1
  have hj (n : ℕ) : angularJCoef n (wallisW n) t ≤ outerJTerm n := by
    rw [outerJTerm,m_eq_wallis]; exact angularJCoef_le (Nat.cast_nonneg _) ht _
  have hx : R^2 < 1 := by nlinarith [mul_pos (show 0 < 1-R by linarith) (show 0 < 1+R by linarith)]
  rw [← hm.tsum_eq]
  apply (abel_cap (fun n => angularJCoef n (wallisW n) t) (sq_nonneg _) hx hm.summable
    (fun i hi => (hj i).trans (outer_tail_caps hi).2)).trans
  have hf : (∑ i ∈ range 5, angularJCoef i (wallisW i) t*(R^2)^i) ≤
      ∑ i ∈ range 5, outerJTerm i*(R^2)^i := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hj i) (pow_nonneg (sq_nonneg _) _)
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hx.le)) _).trans_eq
  norm_num [sum_range_succ,outerMTerm,outerJTerm,outerJ5]
  ring

theorem outer_radius {R : ℝ} (s : ℝ) (hL : 29/50 ≤ R) (hH : R < 1) : G R s ≤ 330559/50000 := by
  have hr : 0 ≤ R := by linarith
  have h₁ := abs_m5_bound hr hH
  have h₂ := abs_j5_bound hr hH s
  have hx : R^2 < 1 := by nlinarith [mul_pos (show 0 < 1-R by linarith) (show 0 < 1+R by linarith)]
  have hmin : 841/2500 ≤ R^2 := by nlinarith [mul_self_le_mul_self (by norm_num : 0 ≤ (29/50:ℝ)) hL]
  have hpoly := outer_weight_bound hmin hx.le
  have hnum : ((29/25)*((1-R^2)*(∫ r in (0:ℝ)..1, polarMean (denFunc (3/2) R) r))+
      (25/29)*((1-R^2)*(∫ r in (0:ℝ)..1, polarMean (fun v => outerNum (phase s) v R*denFunc (5/2) R v) r)))/2
       ≤ 1+1/20+1/576 := by linarith
  calc G R s ≤ 2*Real.pi*(((29/25)*((1-R^2)*(∫ r in (0:ℝ)..1, polarMean (denFunc (3/2) R) r))+
        (25/29)*((1-R^2)*(∫ r in (0:ℝ)..1, polarMean (fun v => outerNum (phase s) v R*denFunc (5/2) R v) r)))/2) := by
          exact (outer_integral_weight hr hH s).trans_eq (by ring)
       _ ≤ 2*Real.pi*(1+1/20+1/576) := mul_le_mul_of_nonneg_left hnum (by positivity)
       _ ≤ _ := by linarith [Real.pi_lt_d6]

end DiskIntegral

namespace DiskIntegral
open Complex Real OMA.S_mo_365805

theorem center_ring_energy {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ‖Ring.choose (1/2 : ℂ) n‖^2 * r^(4*n))
      ((2*Real.pi)⁻¹ * ∫ a in 0..2*Real.pi, A 0 0 r a) := by
  let b (n : ℕ) := Ring.choose (1/2 : ℂ) n * ((r : ℂ)^2)^n
  let g (a : ℝ) := (1+((r : ℂ)*phase a)^2)^(1/2 : ℂ)
  have hunit : ‖(r : ℂ)^2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    nlinarith [mul_pos (sub_pos.mpr hr1) (show 0 < 1+r by linarith)]
  have hb : Summable (fun n => ‖b n‖) := (binomial_sum hunit (1/2)).summable.norm
  have hg (a : ℝ) : HasSum (fun n : ℕ => b n *
      Complex.exp (((2*(n : ℤ) : ℤ) : ℂ)*((a : ℂ)*I))) (g a) := by
    have hw : ‖((r : ℂ)*phase a)^2‖ < 1 := by simpa [norm_pow, norm_mul, phase_norm] using hunit
    have h := binomial_sum hw (1/2)
    apply h.congr_fun
    intro n
    dsimp only [b]
    push_cast
    rw [show (2 : ℂ)*n*((a : ℂ)*I) = (n : ℂ)*(2*((a : ℂ)*I)) by ring,
      Complex.exp_nat_mul]
    rw [show Complex.exp (2*((a : ℂ)*I)) = phase a ^ 2 by
      simpa [phase] using Complex.exp_nat_mul ((a : ℂ)*I) 2]
    simp only [mul_pow]
    ring
  have hm : Function.Injective (fun n : ℕ => 2*(n : ℤ)) := by intro i j h; dsimp at h; omega
  have h := angular_energy _ hm b hb g hg
  have hval (a : ℝ) : ‖g a‖ ^ 2 = A 0 0 r a := by
    dsimp only [g]; rw [square_root_norm]; unfold A
    simpa using (polar_kernel 0 0 r a).symm
  have hbn (n : ℕ) : ‖b n‖ ^ 2 = ‖Ring.choose (1/2 : ℂ) n‖^2*r^(4*n) := by
    simp only [b, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]
    rw [← pow_mul, ← pow_mul]
    congr 2 <;> ring
  simpa only [hbn, hval] using h

end DiskIntegral

namespace DiskIntegral
open OMA.S_mo_365805

theorem center_partial (N : ℕ) :
    (2*Real.pi) * ∑ n ∈ Finset.range N, ‖Ring.choose (1/2 : ℂ) n‖^2 / (4*n+1 : ℝ)
      ≤ G 0 0 := by
  let F (r : ℝ) := ∫ a in 0..2*Real.pi, A 0 0 r a
  have h := integrate_radial_powers (fun n => 4*n) (fun n => ‖Ring.choose (1/2 : ℂ) n‖^2)
    (fun n => sq_nonneg _) (fun r => (2*Real.pi)⁻¹ * F r)
    (radial_integrable (by norm_num : 0 ≤ (0:ℝ)) (by norm_num) 0)
    (fun r hr => center_ring_energy hr.1.le hr.2)
  push_cast at h
  have hs := h.summable.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
  rw [h.tsum_eq, intervalIntegral.integral_const_mul] at hs
  have hp : (0:ℝ) < 2*Real.pi := by positivity
  have he := mul_le_mul_of_nonneg_left hs hp.le
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at he
  simpa only [G, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_mul, F] using he

theorem center_threshold : (330559/50000 : ℝ) ≤ G 0 0 :=
  center_number.le.trans (center_partial 16)

end DiskIntegral

namespace DiskIntegral
open OMA.S_mo_365805

theorem center_phase (s : ℝ) : G 0 s = G 0 0 := by
  rw [disk_energy (by norm_num) (by norm_num) s, disk_energy (by norm_num) (by norm_num) 0]
  simp only [diskCoef,zero_mul,Complex.ofReal_zero]

theorem annular_maximum {R : ℝ} (s : ℝ) (hL : 1/16 ≤ R) (hH : R ≤ 1) :
    G R s ≤ G 0 s := by
  rw [center_phase]
  apply le_trans _ center_threshold
  rcases lt_or_eq_of_le hH with hr|rfl
  · by_cases hm : R ≤ 29/50
    · exact middle_radius s hL hm
    · exact outer_radius s (le_of_lt (lt_of_not_ge hm)) hr
  · norm_num [G]
end DiskIntegral

namespace DiskIntegral

noncomputable def tailPotential (t n : ℝ) : ℝ :=
  ((15/2)^2+(5/3)*50)/(6*n^3) +
  (2*(15/2)*(11/8)+(5/3)*12)*t/(4*n^2) +
  ((11/8)^2+(5/3)*(11/8))*t^2/(2*n)

theorem tail_initial {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    tailPotential t 10 ≤ 3/25+11/50*t^2 := by
  unfold tailPotential
  nlinarith [sq_nonneg (1-t), mul_nonneg (sub_nonneg.mpr h1) h0]

theorem local_tail_weight {t u : ℝ} (ht : 0 ≤ t) (hu : 1 ≤ u) :
    ((15/2+(11/8)*(u+1)*t)^2+(5/3)*(50+12*(u+1)*t+(11/8)*(u+1)^2*t^2)) /
      (2*(u+1)^4) ≤ tailPotential t u-tailPotential t (u+1) := by
  have h₀ : 0 < u := by linarith
  let n := u+1
  have hn : 0 < n := by dsimp [n]; positivity
  have h₂ : 1/n^2 ≤ 1/u-1/n := by dsimp [n]; field_simp; nlinarith
  have h₃ : 2/n^3 ≤ 1/u^2-1/n^2 := by dsimp [n]; field_simp; nlinarith
  have h₄ : 3/n^4 ≤ 1/u^3-1/n^3 := by dsimp [n]; field_simp; nlinarith [sq_nonneg u]
  let A : ℝ := ((15/2)^2+(5/3)*50)/6
  let B : ℝ := (2*(15/2)*(11/8)+(5/3)*12)*t/4
  let C : ℝ := ((11/8)^2+(5/3)*(11/8))*t^2/2
  have hA := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ A by dsimp [A]; positivity)
  have hB := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ B by dsimp [B]; positivity)
  have hC := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C by dsimp [C]; positivity)
  change _ ≤ tailPotential t u-tailPotential t n
  calc _ = A*(3/n^4)+B*(2/n^3)+C*(1/n^2) := by
              dsimp only [A,B,C,n]; field_simp; ring
       _ ≤ A*(1/u^3-1/n^3)+B*(1/u^2-1/n^2)+C*(1/u-1/n) := add_le_add (add_le_add hA hB) hC
       _ = _ := by dsimp only [A,B,C,tailPotential]; ring

end DiskIntegral

namespace DiskIntegral
open OMA.S_mo_365805 Finset Filter

noncomputable def diskTerm (R s : ℝ) (n : ℕ) := ‖diskCoef R s n‖^2/(2*n+1 : ℝ)

theorem disk_term_summable {R : ℝ} (hr : 0 ≤ R) (hr1 : R < 1) (s : ℝ) :
    Summable (diskTerm R s) := by
  have h := integrate_radial_powers (fun n => 2*n) (fun n => ‖diskCoef R s n‖^2) (fun n => sq_nonneg _) _
    (radial_integrable hr hr1 s)
    (fun r hh => ring_energy s (by simpa [abs_of_nonneg hr] using hr1.le) hh.1.le hh.2)
  unfold diskTerm
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h.summable

theorem center_ten (s : ℝ) :
    (∑ n ∈ range 11, diskTerm 0 s n) = 685752361/651755520 := by
  have h := prefix_cartesian 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  simpa [diskTerm,diskCoef,cartCoef,prefixTen,show (⟨0,0⟩ : ℂ) = 0 by rfl] using h

theorem inner_from_terms {R : ℝ} (s : ℝ) (hr : 0 ≤ R) (hH : R ≤ 1/16)
    (hinc : ∀ n : ℕ, 11 ≤ n → diskTerm R s n-diskTerm 0 s n ≤
      R^2*(tailPotential |Real.cos s| (n-1 : ℝ) - tailPotential |Real.cos s| n)) :
    G R s ≤ G 0 s := by
  let t := |Real.cos s|
  have ht := abs_nonneg (Real.cos s)
  have hsq := sq_nonneg R
  have hrest (k : ℕ) :
      (1-R^2)*(∑ n ∈ range (11+k), diskTerm R s n) ≤
      (∑ n ∈ range (11+k), diskTerm 0 s n) - R^2*tailPotential t (10+k) := by
    induction k with
    | zero =>
      simp only [Nat.add_zero,Nat.cast_zero,add_zero]
      rw [center_ten]
      have hp := actual_prefix_ten s hr (by linarith : R ≤ 29/50)
      change (1-R^2)*(∑ n ∈ range 11, diskTerm R s n) ≤ _ at hp
      apply hp.trans
      have hpot := tail_initial ht (Real.abs_cos_le_one s)
      rw [sq_abs] at hpot
      dsimp [t]
      nlinarith [mul_le_mul_of_nonneg_right hpot hsq]
    | succ k ih =>
      rw [show 11+(k+1)=(11+k)+1 by omega, sum_range_succ, sum_range_succ, mul_add]
      have hh := hinc (11+k) (by omega)
      have hh' : diskTerm R s (11+k) - diskTerm 0 s (11+k) ≤
          R^2*(tailPotential t (10+k)-tailPotential t (10+(k+1 : ℕ))) := by
        dsimp only [t]
        convert hh using 2 <;> push_cast <;> ring_nf
      have hnon : 0 ≤ diskTerm R s (11+k) := by unfold diskTerm; positivity
      push_cast at hh' ⊢
      nlinarith [mul_nonneg hsq hnon]
  have hlim (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) := (disk_term_summable hq hq1 s).hasSum.tendsto_sum_nat
  have hle : (1-R^2)*(∑' n, diskTerm R s n) ≤ ∑' n, diskTerm 0 s n := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hlim R hr (by linarith))) (hlim 0 (by norm_num) (by norm_num))
    filter_upwards [eventually_ge_atTop 11] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    have hp : 0 ≤ tailPotential t (10+k) := by dsimp [tailPotential,t]; positivity
    exact (hrest k).trans (sub_le_self _ (mul_nonneg hsq hp))
  rw [disk_energy hr (by linarith),disk_energy (by norm_num) (by norm_num),mul_assoc]
  simpa only [diskTerm,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one] using
    (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*Real.pi))

end DiskIntegral

namespace DiskIntegral

structure Jet where
  v : ℂ
  d : ℂ
  dd : ℂ

noncomputable def jetStep (r : ℝ) (ω : ℂ) (a b : Jet) : Jet :=
  ⟨a.v+(r:ℂ)*ω*b.v, a.d+ω*b.v+(r:ℂ)*ω*b.d, a.dd+2*ω*b.d+(r:ℂ)*ω*b.dd⟩

structure Caps where
  v : ℝ
  d : ℝ
  dd : ℝ

def Covered (W : ℝ) (j : Jet) (c : Caps) := W*‖j.v‖ ≤ c.v ∧ W*‖j.d‖ ≤ c.d ∧ W*‖j.dd‖ ≤ c.dd
def Caps.Below (a b : Caps) := a.v ≤ b.v ∧ a.d ≤ b.d ∧ a.dd ≤ b.dd
theorem Covered.mono {W : ℝ} {j : Jet} {a b : Caps} (h : Covered W j a) (hl : a.Below b) : Covered W j b :=
  ⟨h.1.trans hl.1,h.2.1.trans hl.2.1,h.2.2.trans hl.2.2⟩

noncomputable def weight (n : ℕ) : ℝ := n*Real.sqrt n
theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity
theorem weight_step (n : ℕ) (hn : 2 ≤ n) : weight (n+1) ≤ 15/8*weight n := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₂ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : (n+1 : ℝ) ≤ (3/2)*n := by linarith
  have hs : Real.sqrt (n+1 : ℝ) ≤ (5/4)*Real.sqrt n := by
    have hyy : 0 ≤ (5/4)*Real.sqrt n := by positivity
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ (n+1 : ℝ)),Real.sq_sqrt h₀.le,
      h₁,h₂,hyy, Real.sqrt_nonneg (n+1 : ℝ)]
  unfold weight
  push_cast
  nlinarith only [mul_le_mul h₁ hs (Real.sqrt_nonneg _) (by positivity : 0 ≤ (3/2)*(n:ℝ))]

noncomputable def nextCaps (a b : Caps) : Caps :=
  ⟨a.v+15/128*b.v, a.d+15/8*b.v+15/128*b.d, a.dd+2*(15/8)*b.d+15/128*b.dd⟩

theorem jet_step_bound {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : |r| ≤ 1/16) {ω : ℂ} (hω : ‖ω‖ = 1)
    {a b : Jet} {A B : Caps} (ha : Covered (weight (n+1)) a A) (hb : Covered (weight n) b B) :
    Covered (weight (n+1)) (jetStep r ω a b) (nextCaps A B) := by
  let W := weight (n+1)
  have hW : 0 ≤ W := weight_nonneg _
  have hprev (z : ℂ) (c : ℝ) (hc : weight n*‖z‖ ≤ c) : W*‖z‖ ≤ 15/8*c := by
    have h := mul_le_mul_of_nonneg_right (weight_step n hn) (norm_nonneg z)
    dsimp only [W]; linarith
  have hscaled (z : ℂ) (c : ℝ) (hc : weight n*‖z‖ ≤ c) : W*‖(r:ℂ)*ω*z‖ ≤ (15/128)*c := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hω,mul_one]
    have h := mul_le_mul_of_nonneg_right hr (mul_nonneg hW (norm_nonneg z))
    nlinarith only [h,hprev z c hc]
  have hunit (z : ℂ) (c : ℝ) (hc : weight n*‖z‖ ≤ c) : W*‖ω*z‖ ≤ 15/8*c := by
    simpa only [norm_mul,hω,one_mul] using hprev z c hc
  have hs2 : W*‖2*ω*b.d‖ ≤ 2*(15/8)*B.d := by
    have h := hunit b.d B.d hb.2.1
    norm_num [norm_mul,hω] at h ⊢
    linarith
  have hadd (z w : ℂ) : W*‖z+w‖ ≤ W*‖z‖+W*‖w‖ := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (norm_add_le z w) hW
  refine ⟨(hadd _ _).trans (add_le_add ha.1 (hscaled _ _ hb.1)), ?_, ?_⟩
  · exact (hadd _ _).trans (add_le_add ((hadd _ _).trans (add_le_add ha.2.1 (hunit _ _ hb.1))) (hscaled _ _ hb.2.1))
  · exact (hadd _ _).trans (add_le_add ((hadd _ _).trans (add_le_add ha.2.2 hs2)) (hscaled _ _ hb.2.2))

noncomputable def radCaps (u : ℝ) : Caps := ⟨5/4, 81/80*u, 81/80*u^2⟩
noncomputable def yCaps (u : ℝ) : Caps := ⟨29/20, 13/4+6/5*u, 15+21/4*u+6/5*u^2⟩
noncomputable def bCaps (u : ℝ) : Caps := ⟨5/3, 15/2+11/8*u, 50+12*u+11/8*u^2⟩

theorem cap_rows {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (nextCaps (radCaps v) (yCaps u)).Below (yCaps v) ∧
    (nextCaps (yCaps v) (bCaps u)).Below (bCaps v) := by
  have hv := hu.trans huv
  have hsq := mul_self_le_mul_self hu huv
  dsimp [nextCaps,radCaps,yCaps,bCaps,Caps.Below]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> nlinarith [sq_nonneg u,sq_nonneg v]

end DiskIntegral

namespace DiskIntegral

noncomputable def legPair : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1,0)
  | n+1, x =>
    let (p,q) := legPair n x
    (x*p-(1-x^2)*q/(n+1 : ℝ), x*q+(n+1 : ℝ)*p)

noncomputable def legP (n : ℕ) (x : ℝ) := (legPair n x).1
noncomputable def legQ (n : ℕ) (x : ℝ) := (legPair n x).2

theorem leg_p_next (n : ℕ) (x : ℝ) : legP (n+1) x = x*legP n x-(1-x^2)*legQ n x/(n+1 : ℝ) := rfl
theorem leg_q_next (n : ℕ) (x : ℝ) : legQ (n+1) x = x*legQ n x+(n+1 : ℝ)*legP n x := rfl

theorem leg_deriv (n : ℕ) {x : ℝ} (hd : 0 < 1-x^2) :
    HasDerivAt (legP n) (legQ n x) x ∧
    HasDerivAt (legQ n) ((2*x*legQ n x - n*(n+1 : ℝ)*legP n x)/(1-x^2)) x := by
  induction n with
  | zero =>
    simp only [legP,legQ,legPair,Nat.cast_zero,zero_mul,mul_zero,sub_self,zero_div]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih
    have hden := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)
    constructor
    · have h := ((hasDerivAt_id x).mul hp).sub ((hden.mul hq).div_const (n+1:ℝ))
      change HasDerivAt (fun y => y*legP n y-(1-y^2)*legQ n y/(n+1 : ℝ)) _ x
      apply h.congr_deriv
      rw [leg_q_next]
      dsimp
      field_simp [hd.ne']
      ring
    · have h := ((hasDerivAt_id x).mul hq).add (hp.const_mul (n+1:ℝ))
      change HasDerivAt (fun y => y*legQ n y+(n+1 : ℝ)*legP n y) _ x
      apply h.congr_deriv
      rw [leg_p_next,leg_q_next]
      push_cast
      dsimp
      field_simp [hd.ne']
      ring

noncomputable def legEnergy (n : ℕ) (x : ℝ) :=
  (1-x^2)*((1-x^2)*(legQ n x)^2+(n*(n+1):ℝ)*(legP n x)^2)

theorem leg_energy_deriv (n : ℕ) {x : ℝ} (hd : 0 < 1-x^2) :
    HasDerivAt (legEnergy n) (-2*x*(n*(n+1):ℝ)*(legP n x)^2) x := by
  obtain ⟨hp,hq⟩ := leg_deriv n hd
  have hden := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)
  have h := hden.mul ((hden.mul (hq.pow 2)).add ((hp.pow 2).const_mul (n*(n+1):ℝ)))
  apply h.congr_deriv
  dsimp
  field_simp [hd.ne']
  ring

theorem leg_center_energy (n : ℕ) : legEnergy n 0 ≤ n := by
  induction n with
  | zero => norm_num [legEnergy,legP,legQ,legPair]
  | succ n ih =>
    rcases n with _|n
    · norm_num [legEnergy,legP,legQ,legPair]
    · let k : ℝ := n+1
      have hk : 0 < k := by dsimp [k]; positivity
      have h1 : 0 < k+1 := by positivity
      unfold legEnergy at ih ⊢
      rw [leg_p_next,leg_q_next]
      simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul,zero_mul,zero_add,zero_sub,
        Nat.cast_succ] at ih ⊢
      change (legQ (n+1) 0)^2+k*(k+1)*(legP (n+1) 0)^2 ≤ k at ih
      change ((k+1)*legP (n+1) 0)^2+(k+1)*(k+1+1)*(-(legQ (n+1) 0/(k+1)))^2 ≤ k+1
      have hscaled := mul_le_mul_of_nonneg_left ih (le_of_lt h1)
      apply (mul_le_mul_iff_of_pos_left hk).mp
      field_simp [h1.ne'] at *
      nlinarith [sq_nonneg (legQ (n+1) 0), mul_nonneg hk.le (sq_nonneg (legQ (n+1) 0)),
        mul_le_mul_of_nonneg_left hscaled h1.le]

end DiskIntegral

namespace DiskIntegral
open PowerSeries

noncomputable def numValue : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => -x
  | n+2, x => (1-x^2)*legQ (n+1) x/((n+1 : ℝ)*(n+2))

theorem leg_q_rec (n : ℕ) (x : ℝ) : (n+1 : ℝ)*legQ (n+2) x =
    (2*n+3 : ℝ)*x*legQ (n+1) x-(n+2 : ℝ)*legQ n x := by
  rw [leg_q_next (n+1),leg_q_next n,leg_p_next n]
  push_cast
  field_simp <;> ring

theorem num_rec (n : ℕ) (x : ℝ) : (n+3 : ℝ)*numValue (n+3) x =
    (2*n+3 : ℝ)*x*numValue (n+2) x-n*numValue (n+1) x := by
  rcases n with _|k
  · norm_num [numValue,legQ,legPair]; ring
  · have h := leg_q_rec (k+1) x
    simp only [numValue,Nat.cast_succ,Nat.cast_add,Nat.cast_one] at h ⊢
    have hQ : legQ (k+2+1) x = ((2*((k:ℝ)+1)+3)*x*legQ (k+1+1) x-((k:ℝ)+1+2)*legQ (k+1) x)/((k:ℝ)+1+1) := by
      apply (eq_div_iff (by positivity)).mpr
      simpa only [mul_comm (legQ (k+2+1) x)] using h
    rw [hQ]
    field_simp <;> ring

theorem num_exact {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    coeff n (numeratorSeries x) = (numValue n x : ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|(_|(_|k))
    · exact numerator_zero x
    · simpa [numValue] using numerator_one hx
    · rw [numerator_two hx]
      norm_num [numValue,legQ,legPair]
    · have he := coefficient_recurrence hx k
      dsimp only at he
      rw [ih (k+2) (by omega),ih (k+1) (by omega)] at he
      have hr := congrArg (fun r : ℝ => (r : ℂ)) (num_rec k x)
      push_cast at hr
      apply mul_left_cancel₀ (show (k+3 : ℂ) ≠ 0 by exact_mod_cast (by omega : k+3 ≠ 0))
      linear_combination he-hr

theorem num_deriv (n : ℕ) {x : ℝ} (hx : 0 < 1-x^2) :
    HasDerivAt (numValue (n+1)) (-legP n x) x := by
  rcases n with _|n
  · change HasDerivAt (fun y : ℝ => -y) (-1) x
    exact (hasDerivAt_id x).neg
  · have hq := (leg_deriv (n+1) hx).2
    have hd := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)
    have h := (hd.mul hq).div_const ((n+1 : ℝ)*(n+2))
    apply h.congr_deriv
    dsimp
    push_cast
    field_simp [hx.ne']
    ring

end DiskIntegral

namespace DiskIntegral
open Finset

noncomputable def singleFilter (z : ℂ) (c : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range (n+1), c i*z^(n-i)
noncomputable def doubleFilter (z : ℂ) (c : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range (n+1), c i*((n-i+1:ℂ)*z^(n-i))

theorem filter_zero (z : ℂ) (c : ℕ → ℂ) :
    singleFilter z c 0 = c 0 ∧ doubleFilter z c 0 = c 0 := by
  simp [singleFilter,doubleFilter]
theorem single_next (z : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    singleFilter z c (n+1) = c (n+1)+z*singleFilter z c n := by
  unfold singleFilter
  rw [sum_range_succ,mul_sum]
  simp only [Nat.sub_self,pow_zero,mul_one]
  rw [add_comm]; congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i=(n-i)+1 by have := mem_range.mp hi; omega,pow_succ]
  ring

theorem double_next (z : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    doubleFilter z c (n+1) = singleFilter z c (n+1)+z*doubleFilter z c n := by
  unfold doubleFilter singleFilter
  rw [sum_range_succ, sum_range_succ (f := fun i => c i*z^(n+1-i)),mul_sum]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.cast_add,Nat.cast_one,sub_self,zero_add]
  rw [add_right_comm,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i=(n-i)+1 by have := mem_range.mp hi; omega,pow_succ]
  ring

theorem disk_double_filter (R s : ℝ) (n : ℕ) :
    diskCoef R s n = doubleFilter ((R:ℂ)*phase (-s)) (fun i => PowerSeries.coeff i (numeratorSeries (R*Real.cos s))) n := by
  rw [diskCoef,kernel_as_sum,doubleFilter]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := by simpa using hi
  simp [inverseCoef,Nat.cast_sub h]
end DiskIntegral

namespace DiskIntegral
open Complex

noncomputable def numJet (c r : ℝ) : ℕ → Jet
  | 0 => ⟨1,0,0⟩
  | k+1 => ⟨(numValue (k+1) (r*c) : ℂ), (-c*legP k (r*c) : ℝ),(-c^2*legQ k (r*c) : ℝ)⟩

noncomputable def jetFilters (c r : ℝ) (ω : ℂ) : ℕ → Jet × Jet
  | 0 => (numJet c r 0,numJet c r 0)
  | n+1 =>
    let (y,b) := jetFilters c r ω n
    let yy := jetStep r ω (numJet c r (n+1)) y
    (yy,jetStep r ω yy b)

theorem num_jet_val (c r : ℝ) (n : ℕ) : (numJet c r n).v = (numValue n (r*c) : ℂ) := by
  cases n <;> rfl

theorem filters_val (c r : ℝ) (ω : ℂ) (n : ℕ) :
    (jetFilters c r ω n).1.v = singleFilter ((r:ℂ)*ω) (fun i => (numValue i (r*c):ℂ)) n ∧
    (jetFilters c r ω n).2.v = doubleFilter ((r:ℂ)*ω) (fun i => (numValue i (r*c):ℂ)) n := by
  induction n with
  | zero => simp [jetFilters,num_jet_val,singleFilter,doubleFilter]
  | succ n ih => simp only [jetFilters,jetStep,ih.1,ih.2,num_jet_val,double_next,single_next,and_self]

theorem jet_disk_value (r s : ℝ) (hr : |r| ≤ 1) (n : ℕ) :
    (jetFilters (Real.cos s) r (phase (-s)) n).2.v = diskCoef r s n := by
  have hx : |r*Real.cos s| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hr
  rw [(filters_val _ _ _ _).2,disk_double_filter]
  simp_rw [num_exact hx]

def JetSmooth (f : ℝ → Jet) (r : ℝ) := HasDerivAt (fun x => (f x).v) (f r).d r ∧
    HasDerivAt (fun x => (f x).d) (f r).dd r

theorem step_smooth {a b : ℝ → Jet} {r : ℝ} (ω : ℂ) (ha : JetSmooth a r) (hb : JetSmooth b r) :
    JetSmooth (fun x => jetStep x ω (a x) (b x)) r := by
  have hi : HasDerivAt (fun x : ℝ => (x:ℂ)*ω) ω r := by
    simpa using ((hasDerivAt_id r).ofReal_comp.mul_const ω)
  constructor
  · apply (ha.1.add (hi.mul hb.1)).congr_deriv
    dsimp [jetStep]; ring
  · apply ((ha.2.add (hb.1.const_mul ω)).add (hi.mul hb.2)).congr_deriv
    dsimp [jetStep]; ring

theorem num_jet_smooth (c r : ℝ) (hx : 0 < 1-(r*c)^2) (n : ℕ) : JetSmooth (fun x => numJet c x n) r := by
  rcases n with _|k
  · exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  · have hc : HasDerivAt (fun x : ℝ => x*c) c r := by simpa using (hasDerivAt_id r).mul_const c
    constructor
    · apply (((num_deriv k hx).comp r hc).ofReal_comp).congr_deriv
      dsimp [numJet]; push_cast; ring
    · apply ((((leg_deriv k hx).1.comp r hc).const_mul (-c)).ofReal_comp).congr_deriv
      dsimp [numJet]; push_cast; ring

theorem filters_smooth (c r : ℝ) (ω : ℂ) (hx : 0 < 1-(r*c)^2) (n : ℕ) :
    JetSmooth (fun x => (jetFilters c x ω n).1) r ∧ JetSmooth (fun x => (jetFilters c x ω n).2) r := by
  induction n with
  | zero => exact ⟨num_jet_smooth _ _ hx _,num_jet_smooth _ _ hx _⟩
  | succ n ih =>
    have hy := step_smooth ω (num_jet_smooth _ _ hx (n+1)) ih.1
    exact ⟨hy,step_smooth ω hy ih.2⟩

end DiskIntegral

namespace DiskIntegral
open Complex

private noncomputable def plainNext (a b : Caps) : Caps :=
  ⟨a.v+b.v/16,a.d+b.v+b.d/16,a.dd+2*b.d+b.dd/16⟩

private theorem plain_bound {r : ℝ} (hr : |r| ≤ 1/16) {ω : ℂ} (hω : ‖ω‖=1)
    {a b : Jet} {A B : Caps} (ha : Covered 1 a A) (hb : Covered 1 b B) :
    Covered 1 (jetStep r ω a b) (plainNext A B) := by
  simp only [Covered,one_mul] at ha hb ⊢
  have hs (v : ℂ) (c : ℝ) (hc : ‖v‖ ≤ c) : ‖(r:ℂ)*ω*v‖ ≤ c/16 := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,hω,mul_one]
    exact (mul_le_mul hr hc (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hunit (v : ℂ) : ‖ω*v‖ = ‖v‖ := by rw [norm_mul,hω,one_mul]
  have h2 : ‖2*ω*b.d‖ ≤ 2*B.d := by
    norm_num [norm_mul,hω]; linarith [hb.2.1]
  refine ⟨(norm_add_le _ _).trans (add_le_add ha.1 (hs _ _ hb.1)),?_,?_⟩
  · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha.2.1
      ((hunit _).le.trans hb.1))) (hs _ _ hb.2.1))
  · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha.2.2 h2)) (hs _ _ hb.2.2))

theorem jet_seed {r c : ℝ} (hr : |r| ≤ 1/16) (hc : |c| ≤ 1) {ω : ℂ} (hω : ‖ω‖=1) :
    Covered (weight 2) (jetFilters c r ω 2).1 (yCaps (2*|c|)) ∧
    Covered (weight 2) (jetFilters c r ω 2).2 (bCaps (2*|c|)) := by
  have h0 : Covered 1 (numJet c r 0) ⟨1,0,0⟩ := by norm_num [Covered,numJet]
  have hx : |r*c| ≤ 1/16 := by rw [abs_mul]; exact (mul_le_mul hr hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h₁ : Covered 1 (numJet c r 1) ⟨1/16,1,0⟩ := by
    simpa [Covered,numJet,numValue,legP,legQ,legPair] using And.intro hx hc
  have h₂ : Covered 1 (numJet c r 2) ⟨1/2,1/16,1⟩ := by
    have hsq := mul_self_le_mul_self (abs_nonneg (r*c)) hx
    have hc₂ := mul_self_le_mul_self (abs_nonneg c) hc
    have hd : 0 ≤ 1-(r*c)^2 := by nlinarith [sq_abs (r*c)]
    have hreal : ‖(1:ℂ)-((r:ℂ)*(c:ℂ))^2‖ = 1-(r*c)^2 := by
      rw [show (1:ℂ)-((r:ℂ)*(c:ℂ))^2 = ((1-(r*c)^2 : ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    norm_num [Covered,numJet,numValue,legP,legQ,legPair,abs_div,abs_of_nonneg hd,abs_mul,hreal]
    exact ⟨by nlinarith [sq_nonneg (r*c)],by nlinarith [mul_le_mul hc hx (abs_nonneg _) (by norm_num)],by nlinarith [sq_abs c]⟩
  have hy1 := plain_bound hr hω h₁ h0
  have hb1 := plain_bound hr hω hy1 h0
  have hy2 := plain_bound hr hω h₂ hy1
  have hb2 := plain_bound hr hω hy2 hb1
  change Covered 1 (jetFilters c r ω 2).1 _ at hy2
  change Covered 1 (jetFilters c r ω 2).2 _ at hb2
  norm_num [Covered,plainNext] at hy2 hb2
  have hw : weight 2 ≤ 17/6 := by
    norm_num [weight]; nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  have h (v : ℂ) (a : ℝ) (ha : ‖v‖ ≤ a) : weight 2*‖v‖ ≤ 17/6*a :=
    mul_le_mul hw ha (norm_nonneg _) (by norm_num)
  have hc0 := abs_nonneg c
  rcases hy2 with ⟨yv,yd,ydd⟩
  rcases hb2 with ⟨bv,bd,bdd⟩
  dsimp only [Covered,yCaps,bCaps]
  refine ⟨⟨(h _ _ yv).trans ?_,(h _ _ yd).trans ?_,(h _ _ ydd).trans ?_⟩,
    ⟨(h _ _ bv).trans ?_,(h _ _ bd).trans ?_,(h _ _ bdd).trans ?_⟩⟩ <;> nlinarith [sq_nonneg |c|]
end DiskIntegral

namespace DiskIntegral
open Set

theorem leg_local_energy (n : ℕ) {x : ℝ} (hx : |x| ≤ 1/16) : legEnergy n x ≤ n := by
  have hbd {y : ℝ} (hy : |y| ≤ 1/16) : 0 < 1-y^2 := by
    have := sq_abs y
    nlinarith [mul_self_le_mul_self (abs_nonneg y) hy]
  apply le_trans _ (leg_center_energy n)
  by_cases hpos : 0 ≤ x
  · let D := Icc 0 x
    have hy {y : ℝ} (h : y ∈ D) : 0 < 1-y^2 := hbd (by
      rw [abs_of_nonneg h.1]; exact h.2.trans ((le_abs_self _).trans hx))
    have hmono : AntitoneOn (legEnergy n) D := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun y h => (leg_energy_deriv n (hy h)).continuousAt.continuousWithinAt
      · exact fun y h => (leg_energy_deriv n (hy (interior_subset h))).differentiableAt.differentiableWithinAt
      · intro y h
        have hh := interior_subset h
        rw [(leg_energy_deriv n (hy hh)).deriv]
        have : 0 ≤ y := hh.1
        have : 0 ≤ 2*y*(n*(n+1):ℝ)*(legP n y)^2 := by positivity
        linarith
    exact hmono ⟨le_rfl,hpos⟩ ⟨hpos,le_rfl⟩ hpos
  · have hneg := le_of_not_ge hpos
    let D := Icc x 0
    have hy {y : ℝ} (h : y ∈ D) : 0 < 1-y^2 := hbd (by
      rw [abs_of_nonpos h.2]; exact (neg_le_neg h.1).trans ((neg_le_abs _).trans hx))
    have hmono : MonotoneOn (legEnergy n) D := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun y h => (leg_energy_deriv n (hy h)).continuousAt.continuousWithinAt
      · exact fun y h => (leg_energy_deriv n (hy (interior_subset h))).differentiableAt.differentiableWithinAt
      · intro y h
        have hh := interior_subset h
        rw [(leg_energy_deriv n (hy hh)).deriv]
        have : 0 ≤ -y := neg_nonneg.mpr hh.2
        have : 0 ≤ 2*(-y)*(n*(n+1):ℝ)*(legP n y)^2 := by positivity
        linarith
    exact hmono ⟨le_rfl,hneg⟩ ⟨hneg,le_rfl⟩ hneg

theorem leg_pair_bounds (n : ℕ) {x : ℝ} (hx : |x| ≤ 1/16) :
    (1-x^2)^2*(legQ n x)^2 ≤ n ∧
    (1-x^2)*(n+1:ℝ)*(legP n x)^2 ≤ 1 := by
  have he := leg_local_energy n hx
  unfold legEnergy at he
  have hd : 0 ≤ 1-x^2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg x) hx,sq_abs x]
  have hQ := mul_nonneg (sq_nonneg (1-x^2)) (sq_nonneg (legQ n x))
  have hP : 0 ≤ (1-x^2)*(n*(n+1):ℝ)*(legP n x)^2 := by positivity
  constructor
  · linarith [show (1-x^2)*((1-x^2)*(legQ n x)^2+(n*(n+1):ℝ)*(legP n x)^2) =
      (1-x^2)^2*(legQ n x)^2+(1-x^2)*(n*(n+1):ℝ)*(legP n x)^2 by ring]
  · rcases n with _|k
    · simp [legP,legPair]; positivity
    · apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < (k.succ:ℝ))).mp
      nlinarith

end DiskIntegral

namespace DiskIntegral

theorem num_local_scales (k : ℕ) (hk : 2 ≤ k) {x : ℝ} (hx : |x| ≤ 1/16) :
  ((k+1:ℝ)*Real.sqrt (k+1)*|numValue (k+1) x| ≤ 5/4) ∧
  (Real.sqrt (k+1)*|legP k x| ≤ 81/80) ∧
  (|legQ k x| ≤ (81/80)*Real.sqrt (k+1)) := by
  let m : ℝ := k+1
  let d := 1-x^2
  let p := |legP k x|
  let q := |legQ k x|
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hm : 0 < m := by dsimp [m]; positivity
  have hd : 255/256 ≤ d := by
    dsimp [d]
    nlinarith [mul_self_le_mul_self (abs_nonneg x) hx,sq_abs x]
  have hd' : 0 < d := by linarith
  have h := leg_pair_bounds k hx
  have hq : (d*q)^2 ≤ (k:ℝ) := by simpa only [d,q,mul_pow,sq_abs] using h.1
  have hp : d*m*p^2 ≤ 1 := by simpa only [p,sq_abs,m,d] using h.2
  have hr := Real.sq_sqrt hm.le
  have hs := Real.sqrt_nonneg m
  have hq0 : 0 ≤ q := abs_nonneg _
  have hp0 : 0 ≤ p := abs_nonneg _
  have hqroot : d*q ≤ Real.sqrt k := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity), Real.sqrt_nonneg (k:ℝ), hq]
  have hkd : (80/81:ℝ) ≤ d := by linarith
  have hPsmall : (80/81)^2*(m*p^2) ≤ 1 := by
    calc _ ≤ d*(m*p^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ ≤ _ := by linarith
  have hpbound : Real.sqrt m*p ≤ 81/80 := by
    have hs' : (Real.sqrt m*p)^2 = m*p^2 := by rw [mul_pow,hr]
    nlinarith only [hs',hPsmall]
  have hqbound : q ≤ 81/80*Real.sqrt m := by
    have hsq := Real.sqrt_le_sqrt (show (k:ℝ) ≤ m by dsimp [m]; linarith)
    linarith [mul_le_mul_of_nonneg_right hkd hq0]
  refine ⟨?_,hpbound,hqbound⟩
  have hc : numValue (k+1) x = d*legQ k x/((k:ℝ)*m) := by
    rcases k with _|k
    · omega
    · dsimp only [numValue,d,m]; push_cast; ring
  have hk0 : 0 < (k:ℝ) := by linarith
  have hratio : Real.sqrt m*Real.sqrt k ≤ (5/4)*(k:ℝ) := by
    have hh : m ≤ (25/16)*(k:ℝ) := by dsimp [m]; linarith
    have hs' : (Real.sqrt m*Real.sqrt k)^2 = m*(k:ℝ) := by rw [mul_pow,hr,Real.sq_sqrt hk0.le]
    nlinarith only [hs',mul_le_mul_of_nonneg_right hh hk0.le,hk0.le]
  rw [hc,abs_div,abs_mul,abs_of_pos hd',abs_of_pos (mul_pos hk0 hm)]
  change m*Real.sqrt m*(d*q/((k:ℝ)*m)) ≤ 5/4
  have he : m*Real.sqrt m*(d*q/((k:ℝ)*m)) = (Real.sqrt m*(d*q))/(k:ℝ) := by field_simp
  rw [he, div_le_iff₀ hk0]
  exact (mul_le_mul_of_nonneg_left hqroot hs).trans hratio

end DiskIntegral

namespace DiskIntegral

private theorem num_jet_bound {r c : ℝ} (hr : |r| ≤ 1/16) (hc : |c| ≤ 1) (k : ℕ) (hk : 2 ≤ k) :
    Covered (weight (k+1)) (numJet c r (k+1)) (radCaps ((k+1:ℝ)*|c|)) := by
  have hx : |r*c| ≤ 1/16 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg r) hc).trans hr
  obtain ⟨h0,h1,h2⟩ := num_local_scales k hk hx
  let m : ℝ := k+1
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hcm : 0 ≤ m*|c| := by positivity
  have hs := Real.sq_sqrt hm
  simp only [Covered,weight,numJet,radCaps,Complex.norm_real,Real.norm_eq_abs,Nat.cast_succ,abs_mul,
    abs_neg,abs_pow]
  refine ⟨h0,?_,?_⟩
  · dsimp only [m] at hcm
    nlinarith only [mul_le_mul_of_nonneg_left h1 hcm]
  · change m*Real.sqrt m*(|c|^2*|legQ k (r*c)|) ≤ 81/80*(m*|c|)^2
    have h := mul_le_mul_of_nonneg_left h2 (show 0 ≤ m*Real.sqrt m*|c|^2 by positivity)
    nlinarith only [h,show m*Real.sqrt m*|c|^2*((81/80)*Real.sqrt m) = 81/80*(m*|c|)^2 by
      calc _ = (81/80)*(Real.sqrt m)^2*m*|c|^2 := by ring
           _ = _ := by rw [hs]; ring]

theorem local_filter_bounds {r c : ℝ} (hr : |r| ≤ 1/16) (hc : |c| ≤ 1) {ω : ℂ} (hω : ‖ω‖=1)
    {n : ℕ} (hn : 2 ≤ n) :
    Covered (weight n) (jetFilters c r ω n).1 (yCaps (n*|c|)) ∧
    Covered (weight n) (jetFilters c r ω n).2 (bCaps (n*|c|)) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using jet_seed hr hc hω
  | succ n hn ih =>
    obtain ⟨hy,hb⟩ := ih
    have hrow := cap_rows (u := (n:ℝ)*|c|) (v := (n+1:ℝ)*|c|) (by positivity)
      (by nlinarith [abs_nonneg c])
    have ha := num_jet_bound hr hc n hn
    have hy' := (jet_step_bound hn hr hω ha hy).mono hrow.1
    have hb' := (jet_step_bound hn hr hω hy' hb).mono hrow.2
    simpa only [Nat.cast_succ,jetFilters] using And.intro hy' hb'

end DiskIntegral

namespace DiskIntegral
open Set

theorem second_order_upper {f g h : ℝ → ℝ} {r K : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x ∈ Icc 0 r, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc 0 r, HasDerivAt g (h x) x)
    (h₀ : g 0 = 0) (hh : ∀ x ∈ Icc 0 r, h x ≤ 2*K) :
    f r-f 0 ≤ K*r^2 := by
  have hconst (x : ℝ) : HasDerivAt (fun y => (2*K)*y) (2*K) x := by
    simpa using (hasDerivAt_id x).const_mul (2*K)
  have hd (x : ℝ) (hx : x ∈ Icc 0 r) :=
    (hg x hx).sub (hconst x)
  have hmono : AntitoneOn (fun x => g x-2*K*x) (Icc 0 r) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    · exact fun x h => (hd x h).continuousAt.continuousWithinAt
    · exact fun x h => (hd x (interior_subset h)).hasDerivWithinAt
    · intro x h; exact sub_nonpos.mpr (hh x (interior_subset h))
  have hg' (x : ℝ) (hx : x ∈ Icc 0 r) : g x ≤ 2*K*x := by
    have ha := hmono (left_mem_Icc.mpr hr) hx hx.1
    simpa [h₀] using ha
  have hd₂ (x : ℝ) (hx : x ∈ Icc 0 r) :=
    (hf x hx).sub (((hasDerivAt_id x).pow 2).const_mul K)
  have hmono₂ : AntitoneOn (fun x => f x-K*x^2) (Icc 0 r) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    · exact fun x h => (hd₂ x h).continuousAt.continuousWithinAt
    · exact fun x h => (hd₂ x (interior_subset h)).hasDerivWithinAt
    · intro x h; dsimp; nlinarith [hg' x (interior_subset h)]
  have he := hmono₂ (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  dsimp at he
  nlinarith

theorem norm_energy_increment (f d dd : ℝ → ℂ) {r K : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x ∈ Icc 0 r, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc 0 r, HasDerivAt d (dd x) x)
    (heven : ∀ x, ‖f (-x)‖^2 = ‖f x‖^2)
    (hbound : ∀ x ∈ Icc 0 r, ‖d x‖^2+‖f x‖*‖dd x‖ ≤ K) :
    ‖f r‖^2 - ‖f 0‖^2 ≤ K*r^2 := by
  let g (x : ℝ) := 2*inner ℝ (f x) (d x)
  let h (x : ℝ) := 2*(inner ℝ (d x) (d x)+inner ℝ (f x) (dd x))
  have hf' (x : ℝ) (hx : x ∈ Icc 0 r) : HasDerivAt (fun y => ‖f y‖^2) (g x) x := (hf x hx).norm_sq
  have hg' (x : ℝ) (hx : x ∈ Icc 0 r) : HasDerivAt g (h x) x := by
    apply ((HasDerivAt.inner (𝕜 := ℝ) (hf x hx) (hd x hx)).const_mul 2).congr_deriv
    dsimp only [h]; ring
  have h₀ := hf' 0 (left_mem_Icc.mpr hr)
  have hcomp : HasDerivAt (fun y => ‖f y‖^2) (g 0) (-(0:ℝ)) := by simpa only [neg_zero] using h₀
  have hrev : HasDerivAt (fun y : ℝ => -y) (-1) 0 := (hasDerivAt_id _).neg
  have hneg := hcomp.comp 0 hrev
  change HasDerivAt (fun y : ℝ => ‖f (-y)‖^2) (g 0*(-1)) 0 at hneg
  have hneg' : HasDerivAt (fun y => ‖f y‖^2) (-g 0) 0 := by
    simpa only [heven,mul_neg_one] using hneg
  apply second_order_upper hr hf' hg' (by linarith [h₀.unique hneg'])
  intro x hx
  have ha := real_inner_le_norm (f x) (dd x)
  dsimp only [h]
  rw [real_inner_self_eq_norm_sq]
  linarith [hbound x hx]
end DiskIntegral

namespace DiskIntegral

theorem leg_parity (n : ℕ) (x : ℝ) :
    legP n (-x) = (-1)^n*legP n x ∧ legQ n (-x) = -((-1)^n)*legQ n x := by
  induction n with
  | zero => norm_num [legP,legQ,legPair]
  | succ n ih =>
    simp only [leg_p_next,leg_q_next,pow_succ (-1:ℝ),ih.1,ih.2]
    constructor <;> ring

theorem num_parity (n : ℕ) (x : ℝ) : numValue n (-x) = (-1)^n*numValue n x := by
  rcases n with _|(_|k)
  · norm_num [numValue]
  · norm_num [numValue]
  · simp only [numValue,(leg_parity (k+1) x).2,pow_succ (-1:ℝ)]
    ring

theorem filter_parity (n : ℕ) (c r : ℝ) (ω : ℂ) :
    (jetFilters c (-r) ω n).1.v = (-1)^n*(jetFilters c r ω n).1.v ∧
    (jetFilters c (-r) ω n).2.v = (-1)^n*(jetFilters c r ω n).2.v := by
  induction n with
  | zero => simp [jetFilters,numJet]
  | succ n ih =>
    have hc (k : ℕ) : (numJet c (-r) k).v = (-1)^k*(numJet c r k).v := by
      rw [num_jet_val,num_jet_val,neg_mul,num_parity]
      push_cast; rfl
    dsimp only [jetFilters,jetStep]
    rw [hc,ih.1,ih.2,pow_succ (-1:ℂ)]
    push_cast
    constructor <;> ring

theorem filter_energy_even (c : ℝ) (ω : ℂ) (n : ℕ) (r : ℝ) :
    ‖(jetFilters c (-r) ω n).2.v‖^2 = ‖(jetFilters c r ω n).2.v‖^2 := by
  rw [(filter_parity _ _ _ _).2,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
end DiskIntegral

namespace DiskIntegral
open OMA.S_mo_365805

theorem inner_radius {R : ℝ} (s : ℝ) (hr : 0 ≤ R) (hH : R ≤ 1/16) : G R s ≤ G 0 s := by
  apply inner_from_terms s hr hH
  intro n hn
  let c := Real.cos s
  let t := |c|
  let ω := phase (-s)
  let f (x : ℝ) := (jetFilters c x ω n).2
  let W := weight n
  let P := bCaps ((n:ℝ)*t)
  let K := (P.d^2+P.v*P.dd)/W^2
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hW : 0 < W := by dsimp [W,weight]; positivity
  have hWsq : W^2 = (n:ℝ)^3 := by dsimp [W,weight]; rw [mul_pow,Real.sq_sqrt hn0.le]; ring
  have ht : 0 ≤ t := abs_nonneg _
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hv : 0 ≤ P.v := by dsimp [P,bCaps]; positivity
  have hdd : 0 ≤ P.dd := by dsimp [P,bCaps]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hsmooth (x : ℝ) (hx : x ∈ Set.Icc 0 R) : JetSmooth f x := by
    apply (filters_smooth c x ω _ n).2
    have hxc : |x*c| ≤ 1/16 := by rw [abs_mul,abs_of_nonneg hx.1]; exact (mul_le_of_le_one_right hx.1 hc).trans (hx.2.trans hH)
    nlinarith [mul_self_le_mul_self (abs_nonneg _) hxc,sq_abs (x*c)]
  have hbnd (x : ℝ) (hx : x ∈ Set.Icc 0 R) : ‖(f x).d‖^2+‖(f x).v‖*‖(f x).dd‖ ≤ K := by
    have hh : |x| ≤ 1/16 := by rw [abs_of_nonneg hx.1]; exact hx.2.trans hH
    have hvv : Covered W (f x) P := (local_filter_bounds hh hc (phase_norm (-s)) (n := n) (by omega)).2
    apply (le_div_iff₀ (sq_pos_of_pos hW)).mpr
    have h₁ := pow_le_pow_left₀ (mul_nonneg hW.le (norm_nonneg _)) hvv.2.1 2
    have h₂ := mul_le_mul hvv.1 hvv.2.2 (mul_nonneg hW.le (norm_nonneg _)) hv
    nlinarith only [h₁,h₂]
  have he := norm_energy_increment (fun x => (f x).v) (fun x => (f x).d) (fun x => (f x).dd)
    hr (fun x hx => (hsmooth x hx).1) (fun x hx => (hsmooth x hx).2)
    (filter_energy_even c ω n) hbnd
  have he' : ‖diskCoef R s n‖^2-‖diskCoef 0 s n‖^2 ≤ K*R^2 := by
    dsimp only [f,c,ω] at he
    rwa [jet_disk_value R s (by rw [abs_of_nonneg hr]; linarith),jet_disk_value 0 s (by norm_num)] at he
  have hpos : 0 < 2*(n:ℝ) := by positivity
  have hless : K/(2*n+1 : ℝ) ≤ K/(2*n : ℝ) := div_le_div_of_nonneg_left hK hpos (by linarith)
  have hcoeff : K/(2*n : ℝ) ≤ tailPotential t (n-1:ℝ)-tailPotential t n := by
    have hn11 : (11:ℝ) ≤ n := by exact_mod_cast hn
    have hw := local_tail_weight (t := t) (u := (n:ℝ)-1) ht (by linarith)
    rw [sub_add_cancel] at hw
    apply le_trans _ hw
    dsimp only [K,P,bCaps]
    rw [hWsq]
    exact le_of_eq (by field_simp <;> ring)
  unfold diskTerm
  rw [← sub_div]
  calc _ ≤ (K*R^2)/(2*n+1 : ℝ) := div_le_div_of_nonneg_right he' (by positivity)
       _ = R^2*(K/(2*n+1 : ℝ)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (hless.trans hcoeff) (sq_nonneg _)

end DiskIntegral

theorem OMA.solution : type_of% @OMA.S_mo_365805.main := by
  intro R s hr hR
  by_cases h : R ≤ 1/16
  · exact DiskIntegral.inner_radius s hr h
  · exact DiskIntegral.annular_maximum s (le_of_lt (lt_of_not_ge h)) hR
