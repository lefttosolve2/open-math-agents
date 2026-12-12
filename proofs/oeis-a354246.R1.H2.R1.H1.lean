-- Derived from proofs/oeis-a354246.R1.H2.lean on main
import OMAReductions.R_oeis_a354246_R1_H2_R1
import Mathlib

/-!
# Fixed-argument Fejér estimates for A354246

The even generating function factors into an analytic factor and the
Laguerre generating function. The analytic factor is positive at one and
its coefficients have a summable first moment.

The Bessel integral represents the Laguerre coefficients as gamma averages.
A quadratic substitution and comparison with a complex Gaussian give the
leading Bessel oscillation. The gamma moments control its linearization in
L². The centered gamma transform then gives the coefficient and first
difference limits.
-/

-- Credit: @jknollm

/-!
# Laguerre coefficients and the sign changes of A354246

With `z = 2*x/π` and `t = z^2`, the even generating function has the
form `H(t) * exp(-2*t/(1-t))/(1-t)`. Near `z=1`, the singular
terms in the logarithm of `H` cancel because
`-z/(1-z) + 2*z^2/(1-z^2) = -z/(1+z)`. Evenness gives the
same cancellation at `z=-1`. Thus `H` is analytic for `|t| < 9` and
`H(1) = 4 * exp(-1/2) / π`. Its Taylor coefficients have an absolutely
summable first moment.

The Laguerre generating function supplies the convolution in the first
hypothesis. The second hypothesis is the fixed-argument Fejér estimate at
2 (DLMF 18.15.14), for the ordinary Laguerre coefficients and their first
differences. The first difference at index `n ≥ 1` is
`L_n^(-1)(2) = -(2/n)*L_(n-1)^(1)(2)`.
-/


namespace OMA.A354246ConvolutionTransfer

open OMA.S_oeis_a354246

open Filter Topology

private noncomputable def weight (β : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+2)^β

private theorem div_shift_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2)) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  have hd : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (k:ℝ))).div_atTop hd).const_add 1
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  simp only [Nat.add_sub_cancel, Nat.cast_add]
  field_simp
  ring

private theorem scaled_bound {β C : ℝ} {f u : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hlim : Tendsto (fun n => weight β n * u n - f n) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n, |f n| ≤ M) ∧ ∀ n, |weight β n * u n| ≤ M := by
  have habs : Tendsto (fun n => |weight β n*u n-f n|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_abs.tendsto (0:ℝ)).comp hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (habs.eventually_lt_const (by norm_num : (0:ℝ)<1))
  let S := ∑ j ∈ Finset.range N, |weight β j * u j|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hf 0)
  refine ⟨C+1+S, by linarith, fun n => (hf n).trans (by linarith), ?_⟩
  intro n
  by_cases hn : N ≤ n
  · have hsmall := hN n hn
    calc
      |weight β n * u n| = |(weight β n * u n - f n) + f n| := by ring_nf
      _ ≤ |weight β n*u n-f n| + |f n| := abs_add_le _ _
      _ ≤ C+1+S := by linarith [hf n]
  · have hS' : |weight β n*u n| ≤ S := by
      exact Finset.single_le_sum (f := fun j : ℕ => |weight β j * u j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : n < N))
    linarith

private theorem scale_product {β : ℝ} (n k : ℕ) :
    weight β n =
      (((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2))^β * weight β (n-k) := by
  have hd : 0 < ((n-k:ℕ):ℝ)+2 := by positivity
  unfold weight
  rw [← Real.mul_rpow (by positivity) hd.le, div_mul_cancel₀ _ hd.ne']

private theorem scale_upper {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) {n k : ℕ}
    (hk : k ≤ n) : (((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2))^β ≤ (k:ℝ)+1 := by
  have hk' : (n:ℝ) = ((n-k:ℕ):ℝ)+k := by rw [Nat.cast_sub hk]; ring
  have hden : 0 < ((n-k:ℕ):ℝ)+2 := by positivity
  have hnon : 0 ≤ (k:ℝ)*((n-k:ℕ):ℝ) := by positivity
  have hdiv : ((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2) ≤ (k:ℝ)+1 := by
    rw [div_le_iff₀ hden, hk']
    nlinarith
  exact (Real.rpow_le_rpow (by positivity) hdiv hβ).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ (k:ℝ)+1) hβ')

theorem convolution_tendsto {β C : ℝ} {f u h : ℕ → ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hf : ∀ n, |f n| ≤ C)
    (hslow : ∀ k, Tendsto (fun n : ℕ => f (n-k)-f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n => weight β n*u n-f n) atTop (𝓝 0))
    (hs : Summable (fun k : ℕ => |h k| * ((k:ℝ)+1))) :
    Tendsto (fun n : ℕ =>
      weight β n * (∑ k ∈ Finset.range (n+1), h k * u (n-k)) - (∑' k, h k) * f n)
      atTop (𝓝 0) := by
  obtain ⟨M,hM,hfb,hub⟩ := scaled_bound hf hlim
  let term (n k : ℕ) : ℝ := if k ≤ n then weight β n*u (n-k) else 0
  have hterm (k : ℕ) : Tendsto (fun n => term n k - f n) atTop (𝓝 0) := by
    let R (n : ℕ) := (((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2))^β
    have hr : Tendsto R atTop (𝓝 1) := by
      simpa [R, Function.comp_def] using (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp
        (div_shift_limit k)
    have he := hlim.comp (tendsto_sub_atTop_nat k)
    have h₁ : Tendsto (fun n : ℕ => R n * (weight β (n-k)*u (n-k)-f (n-k)))
        atTop (𝓝 0) := by simpa [Function.comp_def] using hr.mul he
    have hm : Tendsto (fun n => |R n-1| * M) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => R n-1) atTop (𝓝 0) := by
        simpa using hr.sub (tendsto_const_nhds (x := (1:ℝ)))
      simpa [Function.comp_def] using ((continuous_abs.tendsto (0:ℝ)).comp h0).mul (tendsto_const_nhds (x := M))
    have h₂ : Tendsto (fun n : ℕ => (R n-1)*f (n-k)) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ hm
      intro n
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hfb _) (abs_nonneg _)
    have ht := (h₁.add h₂).add (hslow k)
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [term, if_pos hn]
    rw [scale_product (β := β) n k]
    change _ = R n * weight β (n-k) * u (n-k) - f n
    ring
  have h_bound (n k : ℕ) : |term n k - f n| ≤ ((k:ℝ)+1)*(2*M) := by
    have h1 : |term n k| ≤ ((k:ℝ)+1)*M := by
      by_cases hk : k ≤ n
      · simp only [term, if_pos hk]
        rw [scale_product (β := β) n k, mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (scale_upper hβ hβ' hk) (hub _) (abs_nonneg _) (by positivity)
      · simp only [term, if_neg hk, abs_zero]
        exact mul_nonneg (by positivity) hM
    have hkM : 0 ≤ (k:ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
    calc
      |term n k - f n| ≤ |term n k| + |f n| := by simpa [sub_eq_add_neg] using abs_add_le (term n k) (-f n)
      _ ≤ ((k:ℝ)+1)*M + M := add_le_add h1 (hfb n)
      _ ≤ _ := by nlinarith
  have H : Tendsto (fun n => ∑' k, h k * (term n k - f n)) atTop (𝓝 0) := by
    have H' := tendsto_tsum_of_dominated_convergence
      (f := fun n k => h k * (term n k-f n)) (g := fun _ => (0:ℝ)) (hs.mul_right (2*M))
      (fun k => by simpa using (tendsto_const_nhds (x := h k)).mul (hterm k))
      (Eventually.of_forall (fun n k => by
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h_bound n k) (abs_nonneg _)))
    simpa using H'
  have hh : Summable h := by
    refine hs.of_norm_bounded fun k => ?_
    rw [Real.norm_eq_abs]
    have h0 : 0 ≤ |h k| * (k:ℝ) := by positivity
    nlinarith
  refine H.congr fun n => ?_
  have hzero (k : ℕ) (hk : k ∉ Finset.range (n+1)) : h k * term n k = 0 := by
    simp [term, show ¬ k ≤ n by simpa [Finset.mem_range] using hk]
  have hh' : Summable (fun k : ℕ => h k * term n k) :=
    summable_of_ne_finset_zero (s := Finset.range (n+1)) hzero
  simp_rw [mul_sub]
  rw [hh'.tsum_sub (hh.mul_right (f n)), tsum_mul_right, tsum_eq_sum hzero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp [term, hk']
  ring

open Filter Topology Real

private noncomputable def phase (n : ℕ) : ℝ := √(8*((n:ℝ)+2)) + π/4 - π/2

theorem phase_shift (k : ℕ) :
    Tendsto (fun n : ℕ => phase (n-k) - phase n) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  have hs : Tendsto (fun n : ℕ => √(8*((n:ℝ)+2))) atTop atTop := by
    have hc : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using tendsto_sqrt_atTop.comp (hc.const_mul_atTop (by norm_num : (0:ℝ)<8))
  have hden : Tendsto (fun n : ℕ => √(8*((n:ℝ)+2)) + √(8*((n:ℝ)+k+2))) atTop atTop := by
    apply tendsto_atTop_mono _ hs
    intro n
    exact le_add_of_nonneg_right (sqrt_nonneg _)
  have h := (tendsto_const_nhds (x := -8*(k:ℝ))).div_atTop hden
  refine h.congr (fun n => ?_)
  simp only [Nat.add_sub_cancel, Nat.cast_add, phase]
  let r : ℝ := √(8*((n:ℝ)+2))
  let s : ℝ := √(8*((n:ℝ)+k+2))
  change -8*(k:ℝ)/(r+s) = (r+π/4-π/2) - (s+π/4-π/2)
  have hr : 0 < r := sqrt_pos.2 (by positivity)
  have hs' : 0 ≤ s := sqrt_nonneg _
  have hr2 : r^2 = 8*((n:ℝ)+2) := sq_sqrt (by positivity)
  have hs2 : s^2 = 8*((n:ℝ)+k+2) := sq_sqrt (by positivity)
  apply (div_eq_iff (show r+s ≠ 0 by linarith)).2
  nlinarith

theorem phase_cos_shift (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => c*cos (phase (n-k)) - c*cos (phase n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => |c| * |phase (n-k)-phase n|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := |c|)).mul ((continuous_abs.tendsto (0:ℝ)).comp (phase_shift k))
  refine squeeze_zero_norm (fun n => ?_) hl
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (abs_nonneg _)

theorem phase_sin_shift (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => c*sin (phase (n-k)) - c*sin (phase n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => |c| * |phase (n-k)-phase n|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := |c|)).mul ((continuous_abs.tendsto (0:ℝ)).comp (phase_shift k))
  refine squeeze_zero_norm (fun n => ?_) hl
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) (abs_nonneg _)

private noncomputable def laguerreZero (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (-2:ℝ)^j / (j.factorial:ℝ)

private noncomputable def firstDiff (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | n+1 => u (n+1) - u n

private noncomputable def coeff (n : ℕ) : ℝ :=
  A (n+1) * ((π/2)^(2*n) / ((2*n).factorial:ℝ))

private theorem convolution_firstDiff (h u : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1+1), h k * firstDiff u (n+1-k)) =
      (∑ k ∈ Finset.range (n+1+1), h k * u (n+1-k)) -
        (∑ k ∈ Finset.range (n+1), h k * u (n-k)) := by
  rw [Finset.sum_range_succ (fun k => h k * firstDiff u (n+1-k)) (n+1),
    Finset.sum_range_succ (fun k => h k * u (n+1-k)) (n+1)]
  have hEq : (∑ k ∈ Finset.range (n+1), h k * firstDiff u (n+1-k)) =
      ∑ k ∈ Finset.range (n+1), (h k * u (n+1-k) - h k * u (n-k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hsub : n+1-k=(n-k)+1 := by have := Finset.mem_range.mp hk; omega
    rw [hsub, firstDiff, mul_sub]
  rw [hEq, Finset.sum_sub_distrib, Nat.sub_self, firstDiff]
  ring

/-- Convolution with the Taylor coefficients of the analytic factor. -/
def H1 : Prop :=
  ∃ h : ℕ → ℝ, Summable (fun k : ℕ => |h k| * ((k:ℝ)+1)) ∧ 0 < ∑' k, h k ∧
    ∀ n : ℕ, coeff n = ∑ k ∈ Finset.range (n+1), h k * laguerreZero (n-k)

/-- The fixed-argument Laguerre estimates for the phase and its first difference. -/
def H2 : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    Tendsto (fun n : ℕ => weight (1/4) n * laguerreZero n - c*cos (phase n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => weight (3/4) n * firstDiff laguerreZero n + d*sin (phase n)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a354246_R1.H2 := by
  rintro ⟨h,hs,hpos,hcoeff⟩ ⟨c,d,hc,hd,hl0,hl1⟩
  have hbound0 (n : ℕ) : |c*cos (phase n)| ≤ c := by
    rw [abs_mul, abs_of_nonneg hc.le]
    simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (phase n)) hc.le
  have hbound1 (n : ℕ) : |-d*sin (phase n)| ≤ d := by
    rw [abs_mul, abs_neg, abs_of_nonneg hd.le]
    simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (phase n)) hd.le
  have h0 := convolution_tendsto (h := h) (by norm_num : (0:ℝ)≤1/4)
    (by norm_num : (1/4:ℝ)≤1) hbound0 (phase_cos_shift c) hl0 hs
  have hl1' : Tendsto (fun n : ℕ => weight (3/4) n * firstDiff laguerreZero n - (-d)*sin (phase n))
      atTop (𝓝 0) := by simpa only [neg_mul, sub_neg_eq_add] using hl1
  have h1 := convolution_tendsto (h := h) (by norm_num : (0:ℝ)≤3/4)
    (by norm_num : (3/4:ℝ)≤1) hbound1 (phase_sin_shift (-d)) hl1' hs
  unfold OMA.R_oeis_a354246_R1.H2
  dsimp only
  refine ⟨(∑' k, h k)*c, (∑' k, h k)*d, mul_pos hpos hc, mul_pos hpos hd, ?_, ?_⟩
  · apply (tendsto_add_atTop_iff_nat 2).mp
    refine h0.congr (fun n => ?_)
    rw [← hcoeff, weight, coeff, phase, mul_assoc]
    simp [Nat.cast_add, show n+2-1=n+1 by omega]
  · apply (tendsto_add_atTop_iff_nat 2).mp
    apply h1.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : n-1+1=n := by omega
    have hdiff := convolution_firstDiff h laguerreZero (n-1)
    rw [hn'] at hdiff
    have hprev := hcoeff (n-1)
    rw [hn'] at hprev
    rw [hdiff, ← hcoeff n, ← hprev, coeff, coeff, weight, phase]
    simp [Nat.cast_add,show n+2-1=n+1 by omega,show n+1-1=n by omega,
      show n+1-2=n-1 by omega, show n-1+1=n by omega] <;> ring

end OMA.A354246ConvolutionTransfer

/-! The analytic factor obtained by cancelling the first two cosine zeros. -/

namespace OMA.FejerAnalyticFactor
open Filter Topology
open scoped ComplexConjugate NNReal ENNReal

private noncomputable def removeRoots (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -dslope (dslope f 1) (-1) z

private theorem removeRoots_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (removeRoots f) := by
  rw [← differentiableOn_univ]
  unfold removeRoots
  have hi := (Complex.differentiableOn_dslope (c := (1:ℂ)) Filter.univ_mem).mpr hf.differentiableOn
  exact ((Complex.differentiableOn_dslope (c := (-1:ℂ)) Filter.univ_mem).mpr hi).neg

private theorem first_slope_neg_one {f : ℂ → ℂ} (h₁ : f 1 = 0) (h₂ : f (-1) = 0) :
    dslope f 1 (-1) = 0 := by
  rw [dslope_of_ne _ (by norm_num : (-1:ℂ)≠1), slope_def_field, h₁, h₂]
  simp

private theorem mul_removeRoots_eq {f : ℂ → ℂ} (h₁ : f 1 = 0) (h₂ : f (-1) = 0) (z : ℂ) :
    removeRoots f z * (1-z^2) = f z := by
  by_cases hz : z = 1
  · simp [hz,h₁]
  by_cases hm : z = -1
  · simp [hm,h₂]
  rw [removeRoots, dslope_of_ne _ hm, slope_def_field, first_slope_neg_one h₁ h₂,
    dslope_of_ne _ hz, slope_def_field, h₁, sub_zero, sub_zero]
  field_simp [sub_ne_zero.mpr hz, sub_ne_zero.mpr hm]
  ring

private theorem removeRoots_one {f : ℂ → ℂ} (h₁ : f 1 = 0) (h₂ : f (-1) = 0) :
    removeRoots f 1 = -deriv f 1/2 := by
  rw [removeRoots, dslope_of_ne _ (by norm_num : (1:ℂ)≠-1), slope_def_field,
    dslope_same, first_slope_neg_one h₁ h₂]
  norm_num only [sub_zero, sub_neg_eq_add, one_add_one_eq_two]
  ring

private theorem removeRoots_neg_one {f : ℂ → ℂ} (h₁ : f 1 = 0) (h₂ : f (-1) = 0)
    {v : ℂ} (hv : HasDerivAt f v (-1)) :
    removeRoots f (-1) = v/2 := by
  have hloc : dslope f 1 =ᶠ[𝓝 (-1)] fun z => f z/(z-1) := by
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1:ℂ)≠1)] with z hz
    rw [dslope_of_ne _ hz, slope_def_field, h₁, sub_zero]
  have hD : HasDerivAt (fun z : ℂ => f z/(z-1)) (-v/2) (-1) := by
    convert hv.div ((hasDerivAt_id (-1:ℂ)).sub_const 1) (by norm_num) using 1
    all_goals try rfl
    rw [h₂]
    norm_num [id]
    ring
  rw [removeRoots, dslope_same, (hD.congr_of_eventuallyEq hloc).deriv]
  ring

private noncomputable def R : ℂ := (Real.pi:ℂ)/2
private noncomputable def rescaledCos (z : ℂ) : ℂ := Complex.cos (R*z)
private noncomputable def P : ℂ → ℂ := removeRoots rescaledCos

private theorem R_ne_zero : R ≠ 0 := by
  unfold R
  have h : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact div_ne_zero h (by norm_num)

private theorem rescaledCos_one : rescaledCos 1 = 0 := by simp [rescaledCos,R]
private theorem rescaledCos_neg_one : rescaledCos (-1) = 0 := by simp [rescaledCos,R]

private theorem rescaledCos_derivative (z : ℂ) :
    HasDerivAt rescaledCos (-(Complex.sin (R*z))*R) z := by
  change HasDerivAt (Complex.cos ∘ fun w : ℂ => R*w) (-(Complex.sin (R*z))*R) z
  simpa only [mul_one] using (Complex.hasDerivAt_cos (R*z)).comp z
    ((hasDerivAt_id z).const_mul R)

private theorem P_differentiable : Differentiable ℂ P :=
  removeRoots_differentiable (fun z => (rescaledCos_derivative z).differentiableAt)

private theorem P_one : P 1 = R/2 := by
  rw [P, removeRoots_one rescaledCos_one rescaledCos_neg_one, (rescaledCos_derivative 1).deriv]
  simp [R]

private theorem P_neg_one : P (-1) = R/2 := by
  have h : HasDerivAt rescaledCos R (-1) := by simpa [R] using rescaledCos_derivative (-1)
  exact removeRoots_neg_one rescaledCos_one rescaledCos_neg_one h

private theorem rescaledCos_ne_zero {z : ℂ} (hz : ‖z‖ < 3) (h₁ : z ≠ 1) (h₂ : z ≠ -1) :
    rescaledCos z ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hk' : R*z = R*((2*k+1:ℤ):ℂ) := by
    rw [hk]
    unfold R
    push_cast
    ring
  have hz' : z = ((2*k+1:ℤ):ℂ) := mul_left_cancel₀ R_ne_zero hk'
  rw [hz', Complex.norm_intCast] at hz
  have hInt : |2*k+1| < 3 := by exact_mod_cast hz
  have hkCase : k = 0 ∨ k = -1 := by
    have hbounds := abs_lt.mp hInt
    omega
  rcases hkCase with rfl | rfl
  · exact h₁ (by simpa using hz')
  · exact h₂ (by simpa using hz')

private theorem P_ne_zero {z : ℂ} (hz : ‖z‖ < 3) : P z ≠ 0 := by
  by_cases hp : z = 1
  · rw [hp,P_one]
    exact div_ne_zero R_ne_zero (by norm_num)
  by_cases hm : z = -1
  · rw [hm,P_neg_one]
    exact div_ne_zero R_ne_zero (by norm_num)
  intro h
  have hmul := mul_removeRoots_eq rescaledCos_one rescaledCos_neg_one z
  change P z * (1-z^2) = rescaledCos z at hmul
  rw [h, zero_mul] at hmul
  exact rescaledCos_ne_zero hz hp hm hmul.symm


private theorem P_mul (z : ℂ) : P z * (1-z^2) = rescaledCos z :=
  mul_removeRoots_eq rescaledCos_one rescaledCos_neg_one z

private theorem one_sub_sq_ne_zero {z : ℂ} (hp : z ≠ 1) (hm : z ≠ -1) :
    1-z^2 ≠ 0 := by
  have h : 1-z^2 = -(z-1)*(z-(-1)) := by ring
  rw [h]
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hp)) (sub_ne_zero.mpr hm)

private theorem P_even (z : ℂ) : P (-z) = P z := by
  by_cases hp : z = 1
  · simp [hp, P_one, P_neg_one]
  by_cases hm : z = -1
  · simp [hm, P_one, P_neg_one]
  apply mul_right_cancel₀ (one_sub_sq_ne_zero hp hm)
  have h := P_mul (-z)
  rw [neg_sq] at h
  rw [h, P_mul]
  simp [rescaledCos, mul_neg]

private noncomputable def N (z : ℂ) : ℂ :=
  -R*z * Complex.sin (R*z) + 2*z^2*P z

private theorem N_differentiable : Differentiable ℂ N := by
  unfold N
  exact (show Differentiable ℂ (fun z => -R*z*Complex.sin (R*z)) by fun_prop).add
    ((show Differentiable ℂ (fun z : ℂ => (2:ℂ)*z^2) by fun_prop).mul P_differentiable)

private theorem N_one : N 1 = 0 := by
  rw [N, P_one]
  simp [R]
  ring

private theorem N_neg_one : N (-1) = 0 := by
  rw [N, P_neg_one]
  simp [R]
  ring

private noncomputable def Q : ℂ → ℂ := removeRoots N
private noncomputable def H (z : ℂ) : ℂ := (P z)⁻¹ * Complex.exp (Q z / P z)

private theorem Q_differentiable : Differentiable ℂ Q :=
  removeRoots_differentiable N_differentiable

private theorem H_differentiableOn : DifferentiableOn ℂ H (Metric.ball 0 3) := by
  have hne (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) 3) : P z ≠ 0 :=
    P_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  exact (P_differentiable.differentiableOn.inv hne).mul
    ((Q_differentiable.differentiableOn.div P_differentiable.differentiableOn hne).cexp)

private theorem analytic_factor_identity {z : ℂ} (hz : ‖z‖ < 3)
    (hp : z ≠ 1) (hm : z ≠ -1) :
    H z * (Complex.exp (-2*z^2/(1-z^2))/(1-z^2)) =
      Complex.exp (-R*z*Complex.tan (R*z)) / rescaledCos z := by
  have hP := P_ne_zero hz
  have hmul := P_mul z
  have hQ : Q z * (1-z^2) = N z := mul_removeRoots_eq N_one N_neg_one z
  have hsz := one_sub_sq_ne_zero hp hm
  have hcz := rescaledCos_ne_zero hz hp hm
  have hV : Q z/P z - 2*z^2/(1-z^2) = -R*z*Complex.tan (R*z) := by
    rw [Complex.tan, ← show rescaledCos z = Complex.cos (R*z) from rfl, ← hmul,
      ← div_eq_of_eq_mul hsz hQ.symm, N]
    field_simp
    ring
  calc
    H z * (Complex.exp (-2*z^2/(1-z^2))/(1-z^2)) =
        Complex.exp (Q z/P z - 2*z^2/(1-z^2)) / (P z*(1-z^2)) := by
          rw [H]
          have he : Q z/P z + -2*z^2/(1-z^2) = Q z/P z - 2*z^2/(1-z^2) := by ring
          rw [← he, Complex.exp_add]
          field_simp
    _ = _ := by rw [hV, hmul]

private theorem roots_compl_dense : Dense ({(1:ℂ), -1} : Set ℂ)ᶜ :=
  (Set.countable_singleton (-1:ℂ)).insert 1 |>.dense_compl ℂ

private theorem roots_compl_eq {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z : ℂ, z ≠ 1 → z ≠ -1 → f z = g z) (z : ℂ) : f z = g z := by
  have hs : ({(1:ℂ), -1} : Set ℂ)ᶜ ⊆ {w | f w = g w} := by
    intro w hw
    have hm : w ≠ 1 ∧ w ≠ -1 := by simpa using hw
    exact h w hm.1 hm.2
  have hz : z ∈ closure (({(1:ℂ), -1} : Set ℂ)ᶜ) := by rw [roots_compl_dense.closure_eq]; trivial
  exact closure_minimal hs (isClosed_eq hf hg) hz

private theorem N_even (z : ℂ) : N (-z) = N z := by
  simp only [N, mul_neg, neg_sq, P_even, Complex.sin_neg]
  ring

private theorem Q_even (z : ℂ) : Q (-z) = Q z := by
  refine roots_compl_eq (Q_differentiable.continuous.comp continuous_neg)
    Q_differentiable.continuous (fun w hw hm => ?_) z
  change Q (-w) = Q w
  apply mul_right_cancel₀ (one_sub_sq_ne_zero hw hm)
  have hq (v : ℂ) : Q v * (1-v^2) = N v := mul_removeRoots_eq N_one N_neg_one v
  have h' := hq (-w)
  rw [neg_sq] at h'
  rw [h', hq, N_even]

private theorem H_even (z : ℂ) : H (-z) = H z := by simp [H, P_even, Q_even]

private theorem removeRoots_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h₁ : f 1 = 0) (h₂ : f (-1) = 0) (hc : ∀ z, f (conj z) = conj (f z))
    (z : ℂ) : removeRoots f (conj z) = conj (removeRoots f z) := by
  have hr := (removeRoots_differentiable hf).continuous
  refine roots_compl_eq (hr.comp Complex.continuous_conj)
    (Complex.continuous_conj.comp hr) (fun w hw hm => ?_) z
  have hn : conj (1-w^2) ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact one_sub_sq_ne_zero hw hm
  change removeRoots f (conj w) = conj (removeRoots f w)
  apply mul_right_cancel₀ hn
  have hp := congrArg conj (mul_removeRoots_eq h₁ h₂ w)
  rw [map_mul, ← hc] at hp
  rw [hp, map_sub, map_one, map_pow, mul_removeRoots_eq h₁ h₂]

private theorem R_conj : conj R = R := by simp [R, map_ofNat]

private theorem P_conj (z : ℂ) : P (conj z) = conj (P z) := by
  apply removeRoots_conj (fun w => (rescaledCos_derivative w).differentiableAt)
    rescaledCos_one rescaledCos_neg_one
  intro w
  simp [rescaledCos, ← Complex.cos_conj, R_conj]

private theorem Q_conj (z : ℂ) : Q (conj z) = conj (Q z) := by
  apply removeRoots_conj N_differentiable N_one N_neg_one
  intro w
  simp [N, ← Complex.sin_conj, R_conj, P_conj, map_ofNat]

private theorem H_one_pos : 0 < (H 1).re := by
  have hq : ((Q 1).re : ℂ) = Q 1 := Complex.conj_eq_iff_re.mp (by simpa using (Q_conj 1).symm)
  have hp : P 1 = ((Real.pi/4:ℝ):ℂ) := by rw [P_one]; push_cast [R]; ring
  rw [H, hp, ← hq, ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr (by linarith [Real.pi_pos])) (Real.exp_pos _)

private noncomputable def hpSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  cauchyPowerSeries H 0 (5/2)

private theorem H_series : HasFPowerSeriesOnBall H hpSeries 0 ((5/2:ℝ≥0):ℝ≥0∞) := by
  refine (H_differentiableOn.mono ?_).hasFPowerSeriesOnBall (R := (5/2:ℝ≥0)) (c := 0) (by norm_num)
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right, NNReal.coe_div, NNReal.coe_ofNat] at hz
  simpa [Metric.mem_ball, dist_zero_right] using hz.trans_lt (by norm_num : (5/2:ℝ) < 3)

private noncomputable def hComplex (n : ℕ) : ℂ := hpSeries.coeff n

private theorem hComplex_summable_with_weight :
    Summable (fun n : ℕ => ‖hComplex (2*n)‖ * ((n:ℝ)+1)) := by
  have hr : ((2:ℝ≥0):ℝ≥0∞) < hpSeries.radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (by norm_num)) H_series.r_le
  have hs := (hpSeries.summable_norm_mul_pow hr).comp_injective
    (mul_right_injective₀ (two_ne_zero' ℕ))
  refine hs.of_norm_bounded fun n => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have hc : ‖hComplex (2*n)‖ ≤ ‖hpSeries (2*n)‖ := by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
    exact le_rfl
  have hpow (k : ℕ) : (k:ℝ)+1 ≤ 2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn : (n:ℝ) ≤ (↑(2*n:ℕ):ℝ) := by norm_cast; omega
  exact mul_le_mul hc ((show (n:ℝ)+1 ≤ (↑(2*n:ℕ):ℝ)+1 by linarith).trans (hpow (2*n))) (by positivity) (norm_nonneg _)

private theorem hComplex_odd (n : ℕ) : hComplex (2*n+1) = 0 := by
  let L : ℂ →L[ℂ] ℂ := -ContinuousLinearMap.id ℂ ℂ
  have hat : HasFPowerSeriesAt H hpSeries (L 0) := by simpa [L] using H_series.hasFPowerSeriesAt
  have hc := hat.compContinuousLinearMap (u := L)
  have hEq : H ∘ L = H := funext H_even
  rw [hEq] at hc
  have h := hc.eq_formalMultilinearSeries H_series.hasFPowerSeriesAt
  have h' := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p (2*n+1) (fun _ => 1)) h
  change hpSeries (2*n+1) (fun _ => (-1:ℂ)) = hComplex (2*n+1) at h'
  have hm := (hpSeries (2*n+1)).map_smul_univ (fun _ => (-1:ℂ)) (fun _ => 1)
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
  have hodd : Odd (2*n+1) := ⟨n, by omega⟩
  rw [hm, hodd.neg_one_pow] at h'
  change (-1:ℂ) * hComplex (2*n+1) = hComplex (2*n+1) at h'
  linear_combination -(1/2:ℂ)*h'

private theorem hComplex_hasSum : HasSum (fun n => hComplex (2*n)) (H 1) := by
  have hball : (1:ℂ) ∈ Metric.eball 0 ((5/2:ℝ≥0):ℝ≥0∞) := by
    simp only [Metric.mem_eball, edist_zero_right, enorm_one]
    change ((1:ℝ≥0):ℝ≥0∞) < _
    exact ENNReal.coe_lt_coe.mpr (by norm_num)
  have hs : HasSum hComplex (H 1) := by
    change HasSum (fun n => hpSeries.coeff n) (H 1)
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul, zero_add]
      using H_series.hasSum hball
  have he := hs.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : HasSum (fun n => hComplex (2*n+1)) 0 := by simp [hComplex_odd]
  have hh := he.hasSum.even_add_odd ho
  rw [add_zero] at hh
  rw [hs.unique hh]
  exact he.hasSum

noncomputable def hReal (n : ℕ) : ℝ := (hComplex (2*n)).re

theorem hReal_summable : Summable (fun n : ℕ => |hReal n| * ((n:ℝ)+1)) := by
  refine hComplex_summable_with_weight.of_norm_bounded fun n => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)

theorem hReal_tsum_pos : 0 < ∑' n, hReal n := by
  have h := Complex.reCLM.hasSum hComplex_hasSum
  change HasSum hReal (H 1).re at h
  rw [h.tsum_eq]
  exact H_one_pos

noncomputable def Hreal (z : ℝ) : ℝ := (H z).re

theorem hReal_hasSumAt (z : ℝ) (hz : ‖z‖ < 1) :
    HasSum (fun n => hReal n * z^(2*n)) (Hreal z) := by
  have hball : (z:ℂ) ∈ Metric.eball 0 ((5/2:ℝ≥0):ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat,
      coe_nnnorm, Complex.norm_real]
    exact hz.trans (by norm_num)
  let g (n : ℕ) : ℂ := hComplex n * (z:ℂ)^n
  have hs : HasSum g (H z) := by
    simpa only [g, hComplex, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul, mul_comm, zero_add] using H_series.hasSum hball
  have he := hs.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : HasSum (fun n => g (2*n+1)) 0 := by simp [g, hComplex_odd]
  have hh := he.hasSum.even_add_odd ho
  rw [add_zero] at hh
  have he' : HasSum (fun n => g (2*n)) (H z) := hs.unique hh ▸ he.hasSum
  refine (Complex.reCLM.hasSum he').congr fun n => ?_
  simp [g, hReal, ← Complex.ofReal_pow]

theorem real_factor (z : ℝ) (hz : ‖z‖ < 1) :
    Hreal z * (Real.exp (-2*z^2/(1-z^2))/(1-z^2)) =
      Real.exp (-((Real.pi/2)*z)*Real.tan ((Real.pi/2)*z)) / Real.cos ((Real.pi/2)*z) := by
  have hnorm : ‖(z:ℂ)‖ < 1 := by simpa using hz
  have hpos : (z:ℂ) ≠ 1 := by intro h; rw [h, norm_one] at hnorm; linarith
  have hneg : (z:ℂ) ≠ -1 := by intro h; rw [h, norm_neg, norm_one] at hnorm; linarith
  have h := analytic_factor_identity (hnorm.trans (by norm_num)) hpos hneg
  have hR : R = ((Real.pi/2:ℝ):ℂ) := by push_cast [R]; rfl
  rw [rescaledCos, hR, ← Complex.ofReal_mul] at h
  have hK : Complex.exp (-2*(z:ℂ)^2/(1-(z:ℂ)^2))/(1-(z:ℂ)^2) =
      ((Real.exp (-2*z^2/(1-z^2))/(1-z^2):ℝ):ℂ) := by
    push_cast
    rfl
  rw [hK] at h
  have hF : Complex.exp (-((Real.pi/2*z:ℝ):ℂ)*Complex.tan (↑(Real.pi/2*z):ℂ)) /
        Complex.cos (↑(Real.pi/2*z):ℂ) =
      ((Real.exp (-(Real.pi/2*z)*Real.tan (Real.pi/2*z))/Real.cos (Real.pi/2*z):ℝ):ℂ) := by
    push_cast
    rfl
  have hto : -((Real.pi/2:ℝ):ℂ)*(z:ℂ) = -((Real.pi/2*z:ℝ):ℂ) := by
    push_cast
    ring
  rw [hto, hF] at h
  simpa only [Hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    using congrArg Complex.re h


end OMA.FejerAnalyticFactor

/-! The ordinary Laguerre generating function, derived by summing over the
    choice index and the remaining degree. -/

namespace OMA.FejerLaguerreGenerating

noncomputable def laguerre (a : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * a^j / (j.factorial:ℝ)

private noncomputable def term (a y : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((p.1+p.2).choose p.1:ℝ) * a^p.1 / (p.1.factorial:ℝ) * y^(p.1+p.2)

private theorem exp_hasSum (x : ℝ) : HasSum (fun j : ℕ => x^j / (j.factorial:ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem row_hasSum (a : ℝ) {y : ℝ} (hy : ‖y‖ < 1) (j : ℕ) :
    HasSum (fun k => term a y (j,k))
      ((a*y/(1-y))^j / (j.factorial:ℝ) / (1-y)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one j hy).mul_left
    ((a*y)^j / (j.factorial:ℝ))
  convert h using 1
  all_goals try rfl
  · funext k
    simp only [term, Nat.add_comm j k, mul_pow, pow_add]
    ring
  · have hne : 1-y ≠ 0 := sub_ne_zero.mpr (by
      intro he
      rw [← he, norm_one] at hy
      linarith)
    rw [div_pow, pow_succ]
    field_simp

private theorem term_norm (a : ℝ) {y : ℝ} (hy : 0 ≤ y) (p : ℕ × ℕ) :
    ‖term a y p‖ = term |a| y p := by
  simp [term, Real.norm_eq_abs, abs_of_nonneg hy]

private theorem terms_summable (a : ℝ) {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    Summable (fun p : ℕ × ℕ => ‖term a y p‖) := by
  have hb : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy]
  let F := fun p : ℕ × ℕ => ‖term a y p‖
  apply (summable_prod_of_nonneg (f := F) (fun _ => norm_nonneg _)).mpr
  simp only [F, term_norm a hy]
  refine ⟨fun j => (row_hasSum |a| hb j).summable, ?_⟩
  simp_rw [(row_hasSum |a| hb _).tsum_eq]
  exact ((exp_hasSum (|a| * y/(1-y))).div_const (1-y)).summable

private theorem sum_diagonal (a y : ℝ) (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, term a y p) = laguerre a n * y^n := by
  rw [laguerre, Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have he : j+(n-j)=n := by have := Finset.mem_range.mp hj; omega
  simp [term, he]

set_option maxHeartbeats 700000 in
theorem laguerre_generating (a : ℝ) {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    HasSum (fun n : ℕ => laguerre a n * y^n)
      (Real.exp (a*y/(1-y)) / (1-y)) ∧
    Summable (fun n : ℕ => ‖laguerre a n * y^n‖) := by
  have hb : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy]
  have hn := terms_summable a hy hy'
  have hs := hn.of_norm
  have hrows := ((exp_hasSum (a*y/(1-y))).div_const (1-y))
  have hprod : HasSum (term a y) (Real.exp (a*y/(1-y))/(1-y)) := by
    rw [← (hs.hasSum.prod_fiberwise (fun j => row_hasSum a hb j)).unique hrows]
    exact hs.hasSum
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have regroup {g : ℕ × ℕ → ℝ} {x : ℝ} (hg : HasSum g x) :
      HasSum (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g p) x := by
    refine (e.hasSum_iff.mpr hg).sigma (fun n => ?_)
    rw [← Finset.sum_finset_coe g (Finset.HasAntidiagonal.antidiagonal n)]
    exact hasSum_fintype _
  have hp := regroup hprod
  simp_rw [sum_diagonal] at hp
  refine ⟨hp, (regroup hn.hasSum).summable.of_norm_bounded (fun n => ?_)⟩
  rw [Real.norm_of_nonneg (norm_nonneg _), ← sum_diagonal]
  exact norm_sum_le _ _


end OMA.FejerLaguerreGenerating

/-! Convolution for the normalized even Taylor coefficients in A354246. -/
namespace OMA.FejerFactorConvolution

open Filter Topology
open OMA.FejerAnalyticFactor OMA.FejerLaguerreGenerating

private noncomputable def rho : ℝ := Real.pi/2

private theorem rho_pos : 0 < rho := div_pos Real.pi_pos (by norm_num)

private noncomputable def conv (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), hReal k * laguerre (-2) (n-k)

private noncomputable def scaled (m : ℕ) : ℝ :=
  if Even m then conv (m/2) / rho^m else 0

private theorem scaled_even (n : ℕ) : scaled (2*n) = conv n / rho^(2*n) := by
  have he : Even (2*n) := ⟨n, by omega⟩
  simp only [scaled, if_pos he]
  congr 2; omega

private theorem scaled_odd (n : ℕ) : scaled (2*n+1) = 0 := by
  have ho : ¬ Even (2*n+1) := by
    rintro ⟨k,hk⟩
    omega
  simp [scaled, ho]

private theorem hReal_at_summable_norm (z : ℝ) (hz : ‖z‖ < 1) :
    Summable (fun n => ‖hReal n * (z^2)^n‖) := by
  refine hReal_summable.of_norm_bounded fun n => ?_
  rw [norm_norm, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs (hReal n)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hp : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
  exact (pow_le_one₀ (by positivity) hp).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem conv_hasSum (z : ℝ) (hz : ‖z‖ < 1) :
    HasSum (fun n => conv n * z^(2*n)) (OMA.S_oeis_a354246.f (rho*z)) := by
  have hz2 : z^2 < 1 := by
    rw [Real.norm_eq_abs] at hz
    have hz' := abs_lt.mp hz
    nlinarith [mul_pos (sub_pos.mpr hz'.2) (show 0 < 1+z by linarith)]
  obtain ⟨hL, hLabs⟩ := laguerre_generating (-2) (sq_nonneg z) hz2
  have hH : HasSum (fun n => hReal n * (z^2)^n) (Hreal z) := by
    simpa only [pow_mul] using hReal_hasSumAt z hz
  have h := hasSum_sum_range_mul_of_summable_norm (hReal_at_summable_norm z hz) hLabs
  rw [hH.tsum_eq, hL.tsum_eq] at h
  have hf : Hreal z * (Real.exp (-2*z^2/(1-z^2))/(1-z^2)) =
      OMA.S_oeis_a354246.f (rho*z) := by
    simpa only [rho, OMA.S_oeis_a354246.f, neg_mul] using real_factor z hz
  rw [hf] at h
  refine h.congr_fun fun n => ?_
  rw [conv, Finset.sum_mul, pow_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k+(n-k)=n := by have := Finset.mem_range.mp hk; omega
  have hp : (z^2)^n = (z^2)^k * (z^2)^(n-k) := by rw [← pow_add, hkn]
  rw [hp]
  ring

private theorem scaled_even_hasSum (x : ℝ) (hx : ‖x‖ < rho) :
    HasSum (fun n => x^(2*n) * scaled (2*n)) (OMA.S_oeis_a354246.f x) := by
  let z := x/rho
  have hz : ‖z‖ < 1 := by
    change ‖x/rho‖ < 1
    rw [norm_div, Real.norm_of_nonneg rho_pos.le, div_lt_one rho_pos]
    exact hx
  have h := conv_hasSum z hz
  have hnorm : rho*z = x := by dsimp [z]; field_simp [rho_pos.ne']
  rw [hnorm] at h
  refine h.congr_fun fun n => ?_
  rw [scaled_even]
  dsimp [z]
  rw [div_pow]
  ring

private theorem scaled_hasSum (x : ℝ) (hx : ‖x‖ < rho) :
    HasSum (fun n => x^n * scaled n) (OMA.S_oeis_a354246.f x) := by
  have he := scaled_even_hasSum x hx
  have ho : HasSum (fun n => x^(2*n+1) * scaled (2*n+1)) 0 := by simp [scaled_odd]
  have hh := HasSum.even_add_odd (f := fun n : ℕ => x^n * scaled n) he ho
  rwa [add_zero] at hh

private theorem scaled_hasFPowerSeriesAt :
    HasFPowerSeriesAt OMA.S_oeis_a354246.f (FormalMultilinearSeries.ofScalars ℝ scaled) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  refine eventually_of_mem (Metric.ball_mem_nhds (0:ℝ) rho_pos) ?_
  intro x hx
  have hx' : ‖x‖ < rho := by simpa [Metric.mem_ball, dist_zero_right] using hx
  simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
    using scaled_hasSum x hx'

theorem coefficient_convolution (n : ℕ) :
    OMA.S_oeis_a354246.A (n+1) * ((Real.pi/2)^(2*n) / ((2*n).factorial:ℝ)) = conv n := by
  have h := scaled_hasFPowerSeriesAt.eq_formalMultilinearSeries
    scaled_hasFPowerSeriesAt.analyticAt.hasFPowerSeriesAt
  have he := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff (2*n)) h
  simp only [FormalMultilinearSeries.coeff_ofScalars, scaled_even] at he
  have hidx : 2*(n+1)-2=2*n := by omega
  rw [OMA.S_oeis_a354246.A, hidx]
  change iteratedDeriv (2*n) OMA.S_oeis_a354246.f 0 * (rho^(2*n)/↑(2*n).factorial) =
    conv n
  calc
    _ = (iteratedDeriv (2*n) OMA.S_oeis_a354246.f 0 / ↑(2*n).factorial) * rho^(2*n) := by ring
    _ = conv n := by rw [← he, div_mul_cancel₀ _ (pow_ne_zero _ rho_pos.ne')]

theorem weighted_coefficient_convolution :
    ∃ h : ℕ → ℝ, Summable (fun k : ℕ => |h k| * ((k:ℝ)+1)) ∧ 0 < ∑' k, h k ∧
      ∀ n : ℕ, OMA.S_oeis_a354246.A (n+1) * ((Real.pi/2)^(2*n) / ((2*n).factorial:ℝ)) =
        ∑ k ∈ Finset.range (n+1), h k * laguerre (-2) (n-k) :=
  ⟨hReal, hReal_summable, hReal_tsum_pos, coefficient_convolution⟩


end OMA.FejerFactorConvolution

theorem OMA.FejerFactorConvolution.exact_H1 : OMA.A354246ConvolutionTransfer.H1 :=
  weighted_coefficient_convolution


theorem OMA.solution : OMA.R_oeis_a354246_R1_H2_R1.H1 :=
  OMA.FejerFactorConvolution.exact_H1
