import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1
import Mathlib

/-!
# Spherical Fourier integral and positive zeros of the normalized Bessel function

A reduction of the Bessel input for Davies, arXiv:2610.12301, Section 9.
We prove the Poisson integral formula by integrating cosine against the
spherical weight and evaluating the even moments. The derivative and
contiguous identities, and positivity at fixed argument for large order,
show that every positive zero is simple. Removing these roots supplies the
sign of the polynomial certificate. The remaining assertions are the
uniform amplitude bound and the counting distribution of the zeros.
-/

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1_H1_R1

open MeasureTheory Set Filter Finset
namespace DaviesSpherical

/- Poisson's integral for the normalized Bessel series and positivity for sufficiently
large order at any fixed real argument. Both conclusions use the even moments
of the same weight. -/
set_option maxHeartbeats 1500000 in
theorem spherical_integral_data :
    let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
    (∀ a x : ℝ, 0 ≤ a →
      (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) = B (a+1/2) x) ∧
    (∀ a x : ℝ, 0 ≤ a → x^2 < 2*(2*a+3) → 0 < B (a+1/2) x) ∧
    (∀ a x : ℝ, 0 ≤ a → x^2 < 2*a+3 → 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1) := by


  let moment (a : ℝ) (n : ℕ) : ℝ :=
    ∫ u in (-1:ℝ)..1, u^(2*n) * (1-u^2)^a

  have moment_recurrence (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      (2*n+2*a+3) * moment a (n+1) = (2*n+1) * moment a n := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w :=
      (Real.continuous_rpow_const ha).comp (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let f (u : ℝ) := u^(2*n+1)*(1-u^2)^(a+1)
    let df (u : ℝ) := (2*(n:ℝ)+1)*(u^(2*n)*w u) -
      (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
    have fc : Continuous f := by
      exact (continuous_id.pow _).mul ((Real.continuous_rpow_const (by linarith : 0 ≤ a+1)).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2)))
    have deriv (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (df u) u := by
      have hu' : 0 < 1-u^2 := by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      have hbase := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)
      have hpow := (Real.hasDerivAt_rpow_const (Or.inl hu'.ne') (p:=a+1)).comp u hbase
      convert (hasDerivAt_pow (2*n+1) u).mul hpow using 1
      all_goals try rfl
      simp only [df,w,Function.comp_apply,Pi.sub_apply]
      rw [show a+1-1=a by ring, Real.rpow_add_one hu'.ne']
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
        pow_add,pow_one,Nat.reduceSub, zero_sub,Nat.mul_add,Nat.mul_one]
      ring
    have dc : Continuous df := by dsimp [df]; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
      fc.continuousOn deriv (dc.intervalIntegrable _ _)
    have zero : f 1 - f (-1) = 0 := by
      have hp : a+1 ≠ 0 := by linarith
      simp [f,Real.zero_rpow hp]
    rw [zero] at h
    dsimp only [df] at h
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h
    · exact (sub_eq_zero.mp h).symm
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have moment_closed (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      ((4:ℝ)^n * n.factorial * (ascPochhammer ℝ n).eval (a+3/2)) * moment a n =
        ((2*n).factorial:ℝ) * moment a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hidx : 2*(n+1) = (2*n+1)+1 := by omega
      rw [pow_succ,Nat.factorial_succ,ascPochhammer_succ_eval,hidx,Nat.factorial_succ (2*n+1),
        Nat.factorial_succ (2*n)]
      push_cast
      calc
        _ = (2*(n:ℝ)+2)*(4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*
          ((2*n+2*a+3)*moment a (n+1)) := by ring
        _ = (2*(n:ℝ)+2)*(2*n+1)*((4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*moment a n) := by
          rw [moment_recurrence a ha]; ring
        _ = _ := by rw [ih]; ring

  have mass_positive (a : ℝ) (ha : 0 ≤ a) : 0 < moment a 0 := by
    simp only [moment,mul_zero,pow_zero,one_mul]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((Real.continuous_rpow_const ha).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2))).intervalIntegrable _ _
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
    · norm_num



  have cosine_moments (a x : ℝ) (ha : 0 ≤ a) :
      HasSum (fun n : ℕ => ((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*moment a n)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a) := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let F (n : ℕ) (u : ℝ) := ((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
    let b (n : ℕ) (u : ℝ) := (|x|^(2*n)/(2*n).factorial)*w u
    have hb (u : ℝ) : HasSum (fun n => b n u) (Real.cosh |x| * w u) :=
      (Real.hasSum_cosh |x|).mul_right _
    have hsum : HasSum (fun n => ∫ u in (-1:ℝ)..1, F n u)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence b
      · intro n
        exact (by dsimp [F]; fun_prop : Continuous (F n)).aestronglyMeasurable
      · intro n
        filter_upwards [] with u hu
        rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
        have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
        have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
        have hw : 0 ≤ w u := Real.rpow_nonneg hbase _
        simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg hw,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n).factorial)]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hu'
      · exact Filter.Eventually.of_forall (fun u _ => (hb u).summable)
      · convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (Real.cosh |x|) using 1
        exact funext (fun u => (hb u).tsum_eq)
      · exact Filter.Eventually.of_forall (fun u _ => (Real.hasSum_cos (x*u)).mul_right (w u))
    convert hsum using 1
    funext n
    dsimp only [F,moment]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    dsimp [w]
    rw [mul_pow]
    ring

  have normalized_cosine (a x : ℝ) (ha : 0 ≤ a) :
      (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) =
        ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2)) := by
    have hu := (cosine_moments a x ha).div_const (moment a 0)
    have hmass := (mass_positive a ha).ne'
    have denom : (∫ u in (-1:ℝ)..1, (1-u^2)^a) = moment a 0 := by simp [moment]
    rw [denom, ← hu.tsum_eq]
    apply tsum_congr
    intro n
    have hp := (ascPochhammer_pos n (a+3/2) (by linarith : 0 < a+3/2)).ne'
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    have h2f : ((2*n).factorial:ℝ) ≠ 0 := by positivity
    have hc := moment_closed a ha n
    let p := (ascPochhammer ℝ n).eval (a+3/2)
    change 4^n * (n.factorial:ℝ) * p * moment a n = _ at hc
    change p ≠ 0 at hp
    have hpower : (-(x^2)/4)^n = ((-1:ℝ)^n*x^(2*n))/4^n := by
      rw [div_pow,show -(x^2) = (-1:ℝ)*x^2 by ring,mul_pow,pow_mul]
    rw [hpower]
    change ((-1:ℝ)^n*x^(2*n)/(2*n).factorial*moment a n)/moment a 0 =
      ((-1:ℝ)^n*x^(2*n)/4^n)/((n.factorial:ℝ)*p)
    generalize ((-1:ℝ)^n*x^(2*n)) = y
    field_simp [hmass,hp,hf,h2f]
    linear_combination y * hc




  have integral_positive_at_large_order (a x : ℝ) (ha : 0 ≤ a) (hx : x^2 < 2*(2*a+3)) :
      0 < ∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    have r := moment_recurrence a ha 0
    norm_num at r
    have hmass := mass_positive a ha
    have hM1 : 0 < moment a 1 := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*a+3) h]
    have hi : 0 < moment a 0 - x^2/2*moment a 1 := by nlinarith [mul_pos (sub_pos.mpr hx) hM1]
    apply hi.trans_le
    change (∫ u in (-1:ℝ)..1, u^(2*0)*w u) -
        x^2/2*(∫ u in (-1:ℝ)..1, u^(2*1)*w u) ≤ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by change Continuous (fun u => Real.cos (x*u)*w u); fun_prop) _ _)
      intro u hu
      have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
      have hw : 0 ≤ w u := Real.rpow_nonneg hbase _
      have bound := mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=x*u)) hw
      change _ ≤ Real.cos (x*u)*w u
      nlinarith only [bound]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have spherical_cone_start (a x : ℝ) (ha : 0 ≤ a) (hx : x^2 < 2*a+3) :
      let F := (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1,(1-u^2)^a)
      1/2 < F ∧ F ≤ 1 := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    have cc : Continuous (fun u : ℝ => Real.cos (x*u)*w u) := by fun_prop
    have Wpos (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) : 0 ≤ w u := by
      apply Real.rpow_nonneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
    let m := ∫ u in (-1:ℝ)..1,w u
    have hmass : 0 < m := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (wc.intervalIntegrable _ _)
      · intro u hu
        apply Real.rpow_pos_of_pos
        nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      · norm_num
    let m2 := ∫ u in (-1:ℝ)..1,u^2*w u
    have hm : (2*a+3)*m2 = m := by
      simpa only [moment,w,Nat.cast_zero,zero_add,mul_zero,pow_zero,one_mul,Nat.reduceAdd,
        Nat.mul_one] using moment_recurrence a ha 0
    have h2pos : 0 < m2 := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*a+3) h]
    change 1/2 < (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u)/m ∧ _ ≤ 1
    constructor
    · apply (lt_div_iff₀ hmass).mpr
      calc
        (1/2:ℝ)*m < m - x^2/2*m2 := by nlinarith [mul_pos (sub_pos.mpr hx) h2pos]
        _ ≤ _ := by
          dsimp only [m,m2]
          rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub]
          · apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _) (cc.intervalIntegrable _ _)
            intro u hu
            nlinarith only [mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=x*u)) (Wpos u hu)]
          all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    · change (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u)/m ≤ 1
      apply (div_le_one hmass).mpr
      apply intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _) (wc.intervalIntegrable _ _)
      intro u hu
      exact mul_le_of_le_one_left (Wpos u hu) (Real.cos_le_one _)
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  have eq (a x : ℝ) (ha : 0 ≤ a) :
      (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) = B (a+1/2) x := by
    simpa only [B,show a+1/2+1=a+3/2 by ring] using normalized_cosine a x ha
  refine ⟨eq,?_,?_⟩
  rotate_left
  · intro a x ha hx
    change 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1
    rw [← eq a x ha]
    exact spherical_cone_start a x ha hx
  intro a x ha hx
  change 0 < B (a+1/2) x
  rw [← eq a x ha]
  apply div_pos (integral_positive_at_large_order a x ha hx)
  simpa only [moment,mul_zero,pow_zero,one_mul] using mass_positive a ha

end DaviesSpherical

open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace DaviesSpherical

/- The derivative and contiguous identities below reuse the proof of the
trureturing contributors, D5/S3/Analytic/BesselRedheffer/Series.lean and the
Pochhammer shift of KummerRatio/Series.lean, commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Their Apache License, Version 2.0, is available at
https://www.apache.org/licenses/LICENSE-2.0 .
The merged project proof proofs/arxiv-2410.17681.lean includes this material.
Here the auxiliary definitions and facts are local to a single auxiliary theorem. -/
set_option maxHeartbeats 2800000 in
theorem normalized_series_calculus :
    let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
    (∀ ν, B ν 0 = 1) ∧
    (∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x) ∧
    (∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x) := by
  let nbessel := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  have pochhammer_shift (c : ℝ) (n : ℕ) :
      c * (ascPochhammer ℝ n).eval (c + 1) =
        (c + n) * (ascPochhammer ℝ n).eval c := by
    calc
      _ = (ascPochhammer ℝ (n + 1)).eval c := by
        simp [ascPochhammer_succ_left, Polynomial.eval_comp]
      _ = _ := by rw [ascPochhammer_succ_eval]; ring
  let coeff (b : ℝ) (n : ℕ) : ℝ :=
    1 / ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval b)

  have coeff_zero_m4 (b : ℝ) : coeff b 0 = 1 := by simp [coeff]

  have coeff_succ {b : ℝ} (hb : 0 < b) (n : ℕ) :
      coeff b (n + 1) = (1 / (b + n) / (n + 1)) * coeff b n := by
    have hp := (ascPochhammer_pos n b hb).ne'
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [coeff, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp

  have summable_norm_series {b : ℝ} (hb : 0 < b) (t : ℝ) :
      Summable (fun n => ‖coeff b n * t ^ n‖) := by
    have hi : Tendsto (fun n : ℕ => 1 / (b + (n : ℝ))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop b tendsto_natCast_atTop_atTop)
    have hq : Tendsto (fun n : ℕ => (1 / (b + n) / (n + 1)) * t) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_div, one_mul, zero_mul] using
        (hi.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const t
    apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
    have hqn : Tendsto (fun n : ℕ => ‖(1 / (b + n) / (n + 1)) * t‖) atTop (𝓝 0) := by
      simpa using hq.norm
    filter_upwards [hqn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    simp only [norm_norm]
    rw [coeff_succ hb, pow_succ]
    have he : ((1 / (b + (n : ℝ)) / (n + 1)) * coeff b n) * (t ^ n * t) =
        ((1 / (b + n) / (n + 1)) * t) * (coeff b n * t ^ n) := by ring
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

  have nbessel_zero (ν : ℝ) : nbessel ν 0 = 1 := by
    dsimp only [nbessel]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]

  let entire (b t : ℝ) : ℝ := ∑' n : ℕ, coeff b n * t ^ n

  have coeff_deriv_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
      ((n : ℝ) + 1) * coeff b (n + 1) = 1 / b * coeff (b + 1) n := by
    have hp := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hb0 := hb.ne'
    simp only [coeff, ascPochhammer_succ_left, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

  have entire_tail {b : ℝ} (hb : 0 < b) (t : ℝ) :
      entire b t = 1 + ∑' n : ℕ, coeff b (n + 1) * t ^ (n + 1) := by
    simpa [entire, coeff_zero_m4] using (summable_norm_series hb t).of_norm.tsum_eq_zero_add

  have hasDerivAt_entire {b : ℝ} (hb : 0 < b) (t : ℝ) :
      HasDerivAt (entire b) (1 / b * entire (b + 1) t) t := by
    let R : ℝ := |t| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    let g : ℕ → ℝ → ℝ := fun n y => coeff b (n + 1) * y ^ (n + 1)
    let g' : ℕ → ℝ → ℝ := fun n y => 1 / b * coeff (b + 1) n * y ^ n
    let u : ℕ → ℝ := fun n => ‖1 / b‖ * ‖coeff (b + 1) n * R ^ n‖
    have hu : Summable u := (summable_norm_series (by linarith : 0 < b + 1) R).mul_left _
    have hd : ∀ n y, y ∈ Set.Ioo (-R) R → HasDerivAt (g n) (g' n y) y := by
      intro n y hy
      have ht : HasDerivAt (fun z : ℝ => coeff b (n + 1) * z ^ (n + 1))
          (coeff b (n + 1) * (((n + 1 : ℕ) : ℝ) * y ^ n)) y := by
        simpa only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one] using
          ((hasDerivAt_id y).pow (n + 1)).const_mul (coeff b (n + 1))
      convert ht using 1
      dsimp [g']
      simp only [Nat.cast_add, Nat.cast_one]
      rw [← mul_assoc, mul_comm (coeff b (n + 1)), coeff_deriv_m4 hb]
    have hbnd : ∀ n y, y ∈ Set.Ioo (-R) R → ‖g' n y‖ ≤ u n := by
      intro n y hy
      have hyR : ‖y‖ ≤ R := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
      dsimp [g', u]
      simp only [abs_mul, abs_pow, abs_of_pos hR]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      exact pow_le_pow_left₀ (abs_nonneg _) hyR n
    have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
    have ht : t ∈ Set.Ioo (-R) R := by
      dsimp [R]
      constructor <;> linarith [le_abs_self t, neg_abs_le t]
    have hg0 : Summable (fun n => g n 0) := by simp [g]
    have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
      hd hbnd h0 hg0 ht
    have he : (fun y => 1 + ∑' n, g n y) = entire b := by
      ext y
      exact (entire_tail hb y).symm
    have h := hd.const_add 1
    rw [he] at h
    convert h using 1 <;> (try rfl)
    dsimp [g', entire]
    simp_rw [mul_assoc]
    rw [tsum_mul_left]

  have nbessel_eq_entire (ν x : ℝ) :
      nbessel ν x = entire (ν + 1) (-(x ^ 2) / 4) := by
    apply tsum_congr
    intro n
    simp only [coeff, div_eq_mul_inv, mul_comm, one_mul]

  have hasDerivAt_nbessel {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
      HasDerivAt (nbessel ν) (-x / (2 * (ν + 1)) * nbessel (ν + 1) x) x := by
    have hg : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-x / 2) x := by
      convert (((hasDerivAt_id x).pow 2).neg.div_const 4) using 1 <;> first | rfl | (simp; ring)
    have hh := (hasDerivAt_entire (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)).comp x hg
    simp only [Function.comp_def] at hh
    simp_rw [← nbessel_eq_entire] at hh
    convert hh using 1 <;> (try rfl)
    rw [nbessel_eq_entire (ν + 1)]
    have hν0 : ν + 1 ≠ 0 := by linarith
    field_simp

  have coeff_lower_shift_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
      coeff b (n + 1) = coeff (b + 1) (n + 1) +
        1 / (b * (b + 1)) * coeff (b + 2) n := by
    have hb0 := hb.ne'
    have hb1 : b + 1 ≠ 0 := by positivity
    have hp := (ascPochhammer_pos n b hb).ne'
    have hp1 := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
    have hp2 := (ascPochhammer_pos n (b + 2) (by linarith)).ne'
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    have hbn1 : b + 1 + (n : ℝ) ≠ 0 := by positivity
    have hrel := pochhammer_shift (b + 1) n
    have hrepl : (ascPochhammer ℝ n).eval (b + 2) =
        ((b + 1 + n) * (ascPochhammer ℝ n).eval (b + 1)) / (b + 1) := by
      apply (eq_div_iff hb1).mpr
      simpa only [show b + 1 + 1 = b + 2 by ring, mul_comm] using hrel
    simp only [coeff, ascPochhammer_succ_left, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show b + 1 + 1 = b + 2 by ring, hrepl]
    field_simp
    ring

  have entire_contiguous {b : ℝ} (hb : 0 < b) (t : ℝ) :
      entire b t = entire (b + 1) t + t / (b * (b + 1)) * entire (b + 2) t := by
    rw [entire_tail hb, entire_tail (by linarith : 0 < b + 1)]
    have he : (fun n : ℕ => coeff b (n + 1) * t ^ (n + 1)) =
        (fun n => coeff (b + 1) (n + 1) * t ^ (n + 1) +
          t / (b * (b + 1)) * (coeff (b + 2) n * t ^ n)) := by
      ext n
      rw [coeff_lower_shift_m4 hb, pow_succ]
      ring
    have hs1 := (summable_nat_add_iff 1).mpr (summable_norm_series (by linarith : 0 < b + 1) t).of_norm
    have hs2 := (summable_norm_series (by linarith : 0 < b + 2) t).of_norm.mul_left
      (t / (b * (b + 1)))
    rw [he, hs1.tsum_add hs2, tsum_mul_left]
    dsimp only [entire]
    ring

  have nbessel_contiguous {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
      nbessel ν x = nbessel (ν + 1) x -
        x ^ 2 / (4 * (ν + 1) * (ν + 2)) * nbessel (ν + 2) x := by
    simp_rw [nbessel_eq_entire]
    have he := entire_contiguous (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)
    rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 1 + 2 = ν + 2 + 1 by ring] at he
    convert he using 1
    field_simp
    ring

  exact ⟨nbessel_zero, fun _ h => hasDerivAt_nbessel h, fun _ h => nbessel_contiguous h⟩

end DaviesSpherical

namespace DaviesSpherical

/-- A multiple positive zero would propagate to all larger integer translates of the
order. Positivity at fixed argument for large order precludes that possibility. -/
theorem zeros_simple_of_order_shift (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (hpos : ∀ a x : ℝ, 0 ≤ a → x^2 < 2*(2*a+3) → 0 < B (a+1/2) x)
    (ν x : ℝ) (hν : 1/2 ≤ ν) (hx : 0 < x) (hroot : B ν x = 0) :
    ∃ v ≠ 0, HasDerivAt (B ν) v x := by
  refine ⟨_,?_,hd ν (by linarith) x⟩
  intro hz
  have h1 : B (ν+1) x = 0 := (mul_eq_zero.mp hz).resolve_left
    (div_ne_zero (neg_ne_zero.mpr hx.ne') (by nlinarith))
  have vanishes (n : ℕ) : B (ν+n) x = 0 ∧ B (ν+n+1) x = 0 := by
    induction n with
    | zero => simpa using And.intro hroot h1
    | succ n ih =>
      have h := hr (ν+n) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) x
      rw [ih.1,ih.2,zero_sub,zero_eq_neg] at h
      have hn : 0 < ν+(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h2 := (mul_eq_zero.mp h).resolve_left
        (div_ne_zero (pow_ne_zero 2 hx.ne') (by positivity))
      push_cast
      constructor
      · simpa only [add_assoc] using ih.2
      · convert h2 using 2
        ring
  obtain ⟨n,hn⟩ := exists_nat_gt (x^2)
  have hp := hpos (ν+n-1/2) x (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [sub_add_cancel] at hp
  exact hp.ne' (vanishes n).1

end DaviesSpherical

namespace DaviesSpherical

/-- A backwards recurrence for the normalized Bessel series rules out positive
zeros up to the order. The large-order starting estimates come from its integral. -/
theorem positive_before_order (B : ℝ → ℝ → ℝ)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (hstart : ∀ a x : ℝ, 0 ≤ a → x^2 < 2*a+3 → 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1)
    (ν x : ℝ) (hν : 1/2 ≤ ν) (hbound : x^2 ≤ (ν+1)*(ν+2)) :
    0 < B ν x := by
  let good (n : ℕ) := 0 < B (ν+n) x ∧ B (ν+n+1) x ≤ 2*B (ν+n) x
  have down (n : ℕ) (hg : good (n+1)) : good n := by
    let t := ν+n
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have ht : 0 < t := by dsimp [t]; linarith
    have hfactor : (ν+1)*(ν+2) ≤ (t+1)*(t+2) :=
      mul_le_mul (by dsimp [t]; linarith) (by dsimp [t]; linarith)
        (by linarith) (by linarith)
    have hq : 0 ≤ x^2/(4*(t+1)*(t+2)) := by positivity
    have hq' : x^2/(4*(t+1)*(t+2)) ≤ 1/4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hbound.trans hfactor,show 1/4*(4*(t+1)*(t+2))=(t+1)*(t+2) by ring]
    have hg' : 0 < B (t+1) x ∧ B (t+2) x ≤ 2*B (t+1) x := by
      dsimp [good] at hg
      have eq1 : ν+((n+1:ℕ):ℝ) = t+1 := by dsimp [t]; push_cast; ring
      rw [eq1,show t+1+1=t+2 by ring] at hg
      exact hg
    have lo := mul_le_mul_of_nonneg_left hg'.2 hq
    have hi := mul_le_mul_of_nonneg_right hq' (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hg'.1.le)
    change 0 < B t x ∧ B (t+1) x ≤ 2*B t x
    rw [hr t (by linarith) x]
    constructor <;> linarith only [hg'.1,lo,hi]
  obtain ⟨N,hN⟩ := exists_nat_gt (x^2)
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have h0 := hstart (ν+N-1/2) x (by linarith) (by linarith)
  have h1 := hstart (ν+N+1-1/2) x (by linarith) (by linarith)
  rw [sub_add_cancel] at h0 h1
  have hgN : good N := ⟨by linarith [h0.1],by linarith [h0.1,h1.2]⟩
  have propagate (k : ℕ) : good k → good 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (down k h)
  simpa only [Nat.cast_zero,add_zero] using (propagate N hgN).1

end DaviesSpherical

open Set Filter Finset
open scoped Topology
namespace DaviesSpherical

theorem enumerate_roots {f : ℝ → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (hc : Continuous f) (hpos : ∀ x ∈ Icc 0 ν, 0 < f x)
    (hsimple : ∀ x ∈ Ioc ν (2*ν), f x = 0 → ∃ v ≠ 0, HasDerivAt f v x) :
    ∃ (n : ℕ) (j : Fin n → ℝ), Function.Injective j ∧
      (∀ i, j i ∈ Ioc ν (2*ν)) ∧
      (∀ x ∈ Icc 0 (2*ν), f x = 0 ↔ ∃ i, j i = x) ∧
      ∀ g : ℝ → ℝ, (∑ i, g (j i)) = ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ f x = 0}, g z := by
  classical
  let Z := {x : ℝ | x ∈ Ioc ν (2*ν) ∧ f x = 0}
  have eq : Z = Icc 0 (2*ν) ∩ f ⁻¹' {0} := by
    ext x
    change (_ ∧ f x = 0) ↔ _ ∧ f x = 0
    constructor
    · rintro ⟨⟨hx,hu⟩,hz⟩
      exact ⟨⟨hν.trans hx.le,hu⟩,hz⟩
    · rintro ⟨⟨hx,hu⟩,hz⟩
      refine ⟨⟨?_,hu⟩,hz⟩
      by_contra! h
      exact (hpos x ⟨hx,h⟩).ne' hz
  have compact : IsCompact Z := eq ▸ isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have discrete : IsDiscrete Z := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    obtain ⟨v,hv,hd⟩ := hsimple x hx.1 hx.2
    rw [← disjoint_iff]
    apply Filter.disjoint_principal_right.mpr
    filter_upwards [hd.eventually_ne (c:=0) hv] with y hy
    exact fun hh => hy hh.2
  let _ : Fintype Z := (compact.finite discrete).fintype
  let e := (Fintype.equivFin Z).symm
  let j (i : Fin (Fintype.card Z)) : ℝ := (e i).val
  refine ⟨_,j,Subtype.val_injective.comp e.injective,fun i => (e i).property.1,?_,?_⟩
  · intro x hx
    constructor
    · intro h
      have hZ : x ∈ Z := eq ▸ ⟨hx,h⟩
      exact ⟨e.symm ⟨x,hZ⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hZ⟩)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property.2
  · intro g
    change (∑ i, (fun z : Z => g z) (e i)) = ∑ᶠ z : Z, g z
    rw [finsum_eq_sum_of_fintype]
    exact e.sum_comp (fun z : Z => g z)
end DaviesSpherical

open Set Filter Finset
namespace DaviesSpherical

/-- Removing simple roots on a real interval leaves a function of constant sign. -/
theorem sign_after_roots (U : ℝ) (S : Finset ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 U)) (h0 : 0 < f 0)
    (hS : ∀ r ∈ S, r ∈ Ioc 0 U)
    (hZ : ∀ x ∈ Icc 0 U, f x = 0 ↔ x ∈ S)
    (hsimple : ∀ r ∈ S, ∃ c ≠ 0, HasDerivAt f c r) :
    ∀ x ∈ Icc 0 U, 0 ≤ (∏ r ∈ S, (r-x)) * f x := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro x hx
    suffices hh : 0 ≤ f x by simpa using hh
    by_contra! hn
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1
      (hf.mono (Icc_subset_Icc_right hx.2)) (show 0 ∈ Icc (f x) (f 0) from ⟨hn.le,h0.le⟩)
    exact Finset.notMem_empty y ((hZ y ⟨hy.1,hy.2.trans hx.2⟩).mp he)
  | @insert r S hr ih =>
    have hrI := hS r (mem_insert_self _ _)
    have hrzero := (hZ r ⟨hrI.1.le,hrI.2⟩).mpr (mem_insert_self _ _)
    obtain ⟨cr,hcr,hdr⟩ := hsimple r (mem_insert_self _ _)
    let g (x : ℝ) : ℝ := -(dslope f r x)
    have decomp (x : ℝ) : f x = (r-x)*g x := by
      have e := sub_smul_dslope f r x
      simp only [smul_eq_mul,hrzero,sub_zero] at e
      dsimp only [g]
      linarith only [e,show (r-x) * -(dslope f r x) = (x-r)*dslope f r x by ring]
    have hg0 : 0 < g 0 := by
      rw [decomp 0,sub_zero] at h0
      exact pos_of_mul_pos_right h0 hrI.1.le
    have hgc : ContinuousOn g (Icc 0 U) := by
      intro y hy
      apply ContinuousWithinAt.neg
      by_cases h : y = r
      · subst y
        exact (continuousAt_dslope_same.mpr hdr.differentiableAt).continuousWithinAt
      · exact (continuousWithinAt_dslope_of_ne h).mpr (hf y hy)
    have hgz (y : ℝ) (hy : y ∈ Icc 0 U) : g y = 0 ↔ y ∈ S := by
      by_cases h : y = r
      · subst y
        simp only [g,dslope_same,hdr.deriv,neg_eq_zero,hcr,hr]
      · have hfy : f y = 0 ↔ y ∈ S := by simpa [h] using hZ y hy
        rw [decomp y,mul_eq_zero] at hfy
        simpa [sub_ne_zero.mpr (Ne.symm h)] using hfy
    have hgder (y : ℝ) (hy : y ∈ S) : ∃ c ≠ 0, HasDerivAt g c y := by
      have hyne : y ≠ r := by rintro rfl; exact hr hy
      have hyI := hS y (mem_insert_of_mem hy)
      have gy := (hgz y ⟨hyI.1.le,hyI.2⟩).mpr hy
      obtain ⟨c,hc,dy⟩ := hsimple y (mem_insert_of_mem hy)
      have dg : DifferentiableAt ℝ g y :=
        ((differentiableAt_dslope_of_ne hyne).mpr dy.differentiableAt).neg
      refine ⟨_,?_,dg.hasDerivAt⟩
      intro h
      have eq := ((hasDerivAt_const y r).sub (hasDerivAt_id y)).mul dg.hasDerivAt
      have df := eq.congr_of_eventuallyEq (Eventually.of_forall decomp)
      exact hc (by simpa [gy,h] using dy.unique df)
    have inner := ih g hgc hg0 (fun y hy => hS y (mem_insert_of_mem hy)) hgz hgder
    intro x hx
    rw [prod_insert hr,decomp x]
    have hh := mul_nonneg (sq_nonneg (r-x)) (inner x hx)
    nlinarith only [hh]

end DaviesSpherical


open Set Filter Finset
open scoped Topology

/-- Uniform amplitude estimate for the normalized Bessel power series at the
orders d/2-1. In terms of the ordinary Bessel function this is |Jν(x)| ≤ 1. -/
def H1 : Prop :=
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → ∀ x : ℝ, 0 < x →
    let ν := (d:ℝ)/2-1
    |B ν x| ≤ Real.Gamma (ν+1)*(2/x)^ν

/-- Large-order counting of the distinct positive zeros up to twice the order.
The limiting measure is the scaled zero distribution in Davies's argument. -/
def H2 : Prop :=
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun d : ℕ =>
      let ν := (d:ℝ)/2-1
      ν⁻¹ * ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ B ν x = 0}, f (ν^2/(z:ℝ)^2))
      atTop (𝓝 (∫ t in (1/4:ℝ)..1, f t*(Real.sqrt (1-t)/(2*Real.pi*t^((3:ℝ)/2)))))


theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.H1 := by
  classical
  intro amp count
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  obtain ⟨d₁,hamp⟩ := amp
  obtain ⟨hB,hpos,hstart⟩ := DaviesSpherical.spherical_integral_data
  obtain ⟨hzero,hder,hrec⟩ := DaviesSpherical.normalized_series_calculus
  have enumer (d : ℕ) : ∃ (l : ℕ) (j : Fin l → ℝ), 5 ≤ d →
      let ν := (d:ℝ)/2-1
      Function.Injective j ∧ (∀ i, j i ∈ Ioc ν (2*ν)) ∧
      (∀ x ∈ Icc 0 (2*ν), B ν x = 0 ↔ ∃ i, j i=x) ∧
      ∀ g : ℝ → ℝ, (∑ i, g (j i)) = ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ B ν x=0}, g z := by
    by_cases hd : 5 ≤ d
    · let ν : ℝ := (d:ℝ)/2-1
      have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd
      have hv : 1/2 ≤ ν := by dsimp [ν]; linarith
      have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
        (fun x => (hder ν (by linarith) x).continuousAt)
      have positive (x : ℝ) (hx : x ∈ Icc 0 ν) : 0 < B ν x := by
        apply DaviesSpherical.positive_before_order B hrec hstart ν x hv
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by linarith : 0 ≤ ν))]
      have simple (x : ℝ) (hx : x ∈ Ioc ν (2*ν)) (hz : B ν x=0) :
          ∃ v ≠ 0, HasDerivAt (B ν) v x :=
        DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν x hv (by linarith [hx.1]) hz
      obtain ⟨l,j,h⟩ := DaviesSpherical.enumerate_roots (by linarith : 0 ≤ ν) hc positive simple
      exact ⟨l,j,fun _ => h⟩
    · exact ⟨0,Fin.elim0,fun h => (hd h).elim⟩
  choose L j hj using enumer
  refine ⟨max 5 d₁,L,j,?_,?_⟩
  swap
  · intro f hf
    apply (count f hf).congr'
    filter_upwards [eventually_ge_atTop 5] with d hd
    let ν : ℝ := (d:ℝ)/2-1
    exact congrArg (fun y : ℝ => ν⁻¹*y)
      (((hj d hd).2.2.2 (fun x : ℝ => f (ν^2/x^2))).symm)
  intro d hd
  have hd5 : 5 ≤ d := by omega
  have hd1 : d₁ ≤ d := by omega
  let ν : ℝ := (d:ℝ)/2-1
  let a : ℝ := ((d:ℝ)-3)/2
  have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd5
  have hν : 1/2 ≤ ν := by dsimp [ν]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have horder : a+1/2 = ν := by dsimp [a,ν]; ring
  have hrepr (x : ℝ) :
      (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^a) = B ν x := by
    rw [show 2*Real.pi*(x/(2*Real.pi))=x by field_simp]
    simpa only [horder] using hB a x ha
  obtain ⟨hinj,hrange,hroots,_⟩ := hj d hd5
  change (∀ i, ν < j d i ∧ j d i ≤ 2*ν) ∧ _ ∧ _
  refine ⟨hrange,?_,?_⟩
  · intro x hx
    change 0 ≤ (∏ i : Fin (L d), (1-x^2/(j d i)^2)) *
      ((∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^a))
    rw [hrepr]
    let S := Finset.univ.image (j d)
    have hmem (r : ℝ) : r ∈ S ↔ ∃ i, j d i = r := by simp [S]
    have hSI (r : ℝ) (hr : r ∈ S) : r ∈ Ioc 0 (2*ν) := by
      obtain ⟨i,rfl⟩ := (hmem r).mp hr
      exact ⟨lt_trans (by linarith : 0 < ν) (hrange i).1,(hrange i).2⟩
    have hz (r : ℝ) (hr : r ∈ Icc 0 (2*ν)) : B ν r = 0 ↔ r ∈ S :=
      (hroots r hr).trans (hmem r).symm
    have hsimp (r : ℝ) (hr : r ∈ S) : ∃ c ≠ 0, HasDerivAt (B ν) c r := by
      have hy := hSI r hr
      exact DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν r hν hy.1
        ((hz r ⟨hy.1.le,hy.2⟩).mpr hr)
    have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
      (fun r => (hder ν (by linarith) r).continuousAt)
    have hinit : 0 < B ν 0 := by rw [show B ν 0 = 1 from hzero ν]; norm_num
    have nonneg := DaviesSpherical.sign_after_roots (2*ν) S (B ν) hc.continuousOn hinit hSI hz hsimp x hx
    dsimp only [S] at nonneg
    rw [Finset.prod_image hinj.injOn] at nonneg
    have fact (i : Fin (L d)) : 1-x^2/(j d i)^2=(j d i-x)*((j d i+x)/(j d i)^2) := by
      have hp : 0 < j d i := lt_trans (by linarith : 0 < ν) (hrange i).1
      field_simp
      ring
    have hp : 0 ≤ ∏ i : Fin (L d), (j d i+x)/(j d i)^2 := by
      apply Finset.prod_nonneg
      intro i _
      exact div_nonneg (add_nonneg (le_trans (by linarith : 0 ≤ ν) (hrange i).1.le) hx.1) (sq_nonneg _)
    simp_rw [fact]
    rw [Finset.prod_mul_distrib]
    linarith only [mul_nonneg nonneg hp,show (∏ i : Fin (L d), (j d i-x))*(∏ i : Fin (L d), (j d i+x)/(j d i)^2)*B ν x =
      ((∏ i : Fin (L d), (j d i-x))*B ν x)*(∏ i : Fin (L d), (j d i+x)/(j d i)^2) by ring]
  · intro x hx
    change |(∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^a)| ≤ _
    rw [hrepr]
    exact hamp d hd1 x hx

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1_H1_R1
