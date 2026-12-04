import OMAStatements.S_mo_496065
import Mathlib.Analysis.ODE.ExistUnique



open Set

namespace OMA.GegenbauerPreparation

lemma normalized_at_one (ℓ ν : ℝ) : OMA.S_mo_496065.gegenbauer ℓ ν 1 = 1 := by
  simp [OMA.S_mo_496065.gegenbauer]

lemma coefficient_recurrence (a b c : ℝ) (hc : 0 < c) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (c + n) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (a + n) * (b + n) * ordinaryHypergeometricCoefficient a b c n := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hp : (ascPochhammer ℝ n).eval c ≠ 0 := (ascPochhammer_pos n c hc).ne'
  have hcn : c + n ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_right,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

lemma coefficient_shift (a b c : ℝ) (hc : 0 < c) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (a * b / c) * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hp : (ascPochhammer ℝ n).eval (c + 1) ≠ 0 :=
    (ascPochhammer_pos n (c + 1) (by linarith)).ne'
  have hc0 : c ≠ 0 := hc.ne'
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_left,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

lemma one_le_hypergeometric_radius (a b c : ℝ) :
    1 ≤ (ordinaryHypergeometricSeries ℝ a b c).radius := by
  by_cases h : ∀ n : ℕ, (n : ℝ) ≠ -a ∧ (n : ℝ) ≠ -b ∧ (n : ℝ) ≠ -c
  · rw [ordinaryHypergeometricSeries_radius_eq_one ℝ a b c h]
  · push Not at h
    obtain ⟨n, h⟩ := h
    by_cases ha : (n : ℝ) = -a
    · have ha' : a = -(n : ℝ) := by linarith
      rw [ha', ordinaryHypergeometric_radius_top_of_neg_nat₁]
      exact le_top
    by_cases hb : (n : ℝ) = -b
    · have hb' : b = -(n : ℝ) := by linarith
      rw [hb', ordinaryHypergeometric_radius_top_of_neg_nat₂]
      exact le_top
    have hc : c = -(n : ℝ) := by have := h ha hb; linarith
    rw [hc, ordinaryHypergeometric_radius_top_of_neg_nat₃]
    exact le_top

lemma hypergeometric_analyticAt (a b c z : ℝ) (hz : |z| < 1) :
    AnalyticAt ℝ (ordinaryHypergeometric a b c) z := by
  apply (ordinaryHypergeometricSeries ℝ a b c).analyticOnNhd
  apply lt_of_lt_of_le _ (one_le_hypergeometric_radius a b c)
  rw [edist_zero_right]
  change ‖z‖ₑ < 1
  have hn : ‖z‖ < 1 := by simpa only [Real.norm_eq_abs] using hz
  simpa only [← ofReal_norm, ENNReal.ofReal_lt_one] using hn

noncomputable def soninEnergy (k : ℝ) (y v : ℝ → ℝ) (x : ℝ) : ℝ :=
  k * y x ^ 2 + (1 - x ^ 2) * v x ^ 2

lemma hasDerivAt_soninEnergy {ℓ k x : ℝ} {y v : ℝ → ℝ} {a : ℝ}
    (hy : HasDerivAt y (v x) x) (hv : HasDerivAt v a x)
    (hode : (1 - x ^ 2) * a - (2 * ℓ + 1) * x * v x + k * y x = 0) :
    HasDerivAt (soninEnergy k y v) (4 * ℓ * x * v x ^ 2) x := by
  have h := ((hy.pow 2).const_mul k).add
    (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).pow 2)).mul (hv.pow 2))
  change HasDerivAt (soninEnergy k y v) _ x at h
  convert h using 1
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, Pi.pow_apply,
    Pi.sub_apply, sub_zero, one_mul, mul_one]
  have hm := congrArg (fun z : ℝ => z * v x) hode
  nlinarith [hm]

lemma soninEnergy_nonneg_difference {k x : ℝ} {y v : ℝ → ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    k * y x ^ 2 ≤ soninEnergy k y v x := by
  unfold soninEnergy
  have h : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact le_add_of_nonneg_right (mul_nonneg h (sq_nonneg _))

lemma ode_sonin_bound_positive_half {ℓ k : ℝ} (hl : 0 ≤ ℓ) (hk : 0 < k)
    {y v : ℝ → ℝ} (hyc : ContinuousOn y (Icc 0 1))
    (hvc : ContinuousOn v (Icc 0 1)) (hone : y 1 = 1)
    (hy : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt y (v x) x)
    (hv : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ a : ℝ, HasDerivAt v a x ∧
      (1 - x ^ 2) * a - (2 * ℓ + 1) * x * v x + k * y x = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, |y x| ≤ 1 := by
  have hm : MonotoneOn (soninEnergy k y v) (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun x => 4 * ℓ * x * v x ^ 2)
    · unfold soninEnergy
      fun_prop
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨a, hva, hode⟩ := hv x hx
      exact (hasDerivAt_soninEnergy (hy x hx) hva hode).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) hx.1.le) (sq_nonneg _)
  intro x hx
  have hb := hm hx (show (1 : ℝ) ∈ Icc 0 1 by simp) hx.2
  have he := soninEnergy_nonneg_difference
    (y := y) (v := v) (k := k) (show x ∈ Icc (-1 : ℝ) 1 by constructor <;> linarith [hx.1, hx.2])
  have he1 : soninEnergy k y v 1 = k := by simp [soninEnergy, hone]
  rw [he1] at hb
  have hsq : y x ^ 2 ≤ 1 := (mul_le_mul_iff_right₀ hk).mp (by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith

end OMA.GegenbauerPreparation


open Set

namespace OMA.GegenbauerPreparation

lemma hypergeometric_derivative_series (a b c z : ℝ) (hz : |z| < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      (∑' n : ℕ, (n + 1 : ℝ) * ordinaryHypergeometricCoefficient a b c (n + 1) * z ^ n) z := by
  let p := ordinaryHypergeometricSeries ℝ a b c
  have hz1 : ‖z‖ₑ < (1 : ENNReal) := by
    have hn : ‖z‖ < 1 := by simpa only [Real.norm_eq_abs] using hz
    simpa only [← ofReal_norm, ENNReal.ofReal_lt_one] using hn
  have hzr : ‖z‖ₑ < p.radius := hz1.trans_le (one_le_hypergeometric_radius a b c)
  have hd := (p.hasFDerivAt_sum hzr).hasDerivAt
  have hzd : z ∈ Metric.eball 0 p.derivSeries.radius := by
    simpa only [Metric.mem_eball, edist_zero_right] using
      hzr.trans_le p.radius_le_radius_derivSeries
  have hs := (ContinuousLinearMap.apply ℝ ℝ 1).hasSum (p.derivSeries.hasSum hzd)
  change HasSum (fun n => (p.derivSeries n (fun _ => z)) 1) ((p.derivSeries.sum z) 1) at hs
  have he : (p.derivSeries.sum z) 1 =
      ∑' n : ℕ, (n + 1 : ℝ) * ordinaryHypergeometricCoefficient a b c (n + 1) * z ^ n := by
    rw [← hs.tsum_eq]
    apply tsum_congr
    intro n
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_apply, FormalMultilinearSeries.derivSeries_coeff_one,
      smul_eq_mul]
    simp only [p, ordinaryHypergeometricSeries, FormalMultilinearSeries.coeff_ofScalars]
    ring
  rw [he] at hd
  exact hd

lemma hasDerivAt_hypergeometric (a b c z : ℝ) (hc : 0 < c) (hz : |z| < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      ((a * b / c) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) z := by
  have hd := hypergeometric_derivative_series a b c z hz
  convert hd using 1
  rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  change (a * b / c) * (ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n * z ^ n) = _
  rw [← mul_assoc, ← coefficient_shift a b c hc n]
  simp only [Nat.cast_add, Nat.cast_one]

end OMA.GegenbauerPreparation


open Set

namespace OMA.GegenbauerPreparation

lemma hypergeometric_hasSum (a b c z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => ordinaryHypergeometricCoefficient a b c n * z ^ n)
      (ordinaryHypergeometric a b c z) := by
  have hz1 : ‖z‖ₑ < (1 : ENNReal) := by
    have hn : ‖z‖ < 1 := by simpa only [Real.norm_eq_abs] using hz
    simpa only [← ofReal_norm, ENNReal.ofReal_lt_one] using hn
  have h := (ordinaryHypergeometricSeries ℝ a b c).hasSum
    (show z ∈ Metric.eball 0 (ordinaryHypergeometricSeries ℝ a b c).radius by
      simpa only [Metric.mem_eball, edist_zero_right] using
        hz1.trans_le (one_le_hypergeometric_radius a b c))
  simpa only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul] using! h

lemma hypergeometric_derivative_hasSum (a b c z : ℝ) (hc : 0 < c) (hz : |z| < 1) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) *
      ordinaryHypergeometricCoefficient a b c (n + 1) * z ^ n)
      ((a * b / c) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) := by
  have h := (hypergeometric_hasSum (a + 1) (b + 1) (c + 1) z hz).mul_left (a * b / c)
  have heq : (fun n : ℕ => (a * b / c) *
      (ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n * z ^ n)) =
      (fun n : ℕ => (n + 1 : ℝ) * ordinaryHypergeometricCoefficient a b c (n + 1) * z ^ n) := by
    funext n
    rw [← mul_assoc, ← coefficient_shift a b c hc n]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [heq] at h
  exact h

lemma coefficient_shift_twice (a b c : ℝ) (hc : 0 < c) (n : ℕ) :
    (n + 2 : ℝ) * (n + 1 : ℝ) * ordinaryHypergeometricCoefficient a b c (n + 2) =
      (a * b / c) * ((a + 1) * (b + 1) / (c + 1)) *
        ordinaryHypergeometricCoefficient (a + 2) (b + 2) (c + 2) n := by
  have h1 := coefficient_shift a b c hc (n + 1)
  have h2 := coefficient_shift (a + 1) (b + 1) (c + 1) (by linarith) n
  norm_num only [Nat.cast_add, Nat.cast_one] at h1 h2
  have ha : a + 1 + 1 = a + 2 := by ring
  have hb : b + 1 + 1 = b + 2 := by ring
  have hc2 : c + 1 + 1 = c + 2 := by ring
  rw [ha, hb, hc2] at h2
  calc
    _ = (n + 1 : ℝ) * ((n + 1 + 1 : ℝ) *
        ordinaryHypergeometricCoefficient a b c (n + 1 + 1)) := by rw [show n + 2 = n + 1 + 1 by omega]; ring
    _ = (n + 1 : ℝ) * ((a * b / c) *
        ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) (n + 1)) := by rw [h1]
    _ = _ := by rw [mul_left_comm, h2, mul_assoc]

lemma hypergeometric_second_hasSum (a b c z : ℝ) (hc : 0 < c) (hz : |z| < 1) :
    HasSum (fun n : ℕ => (n + 2 : ℝ) * (n + 1 : ℝ) *
      ordinaryHypergeometricCoefficient a b c (n + 2) * z ^ n)
      ((a * b / c) * ((a + 1) * (b + 1) / (c + 1)) *
        ordinaryHypergeometric (a + 2) (b + 2) (c + 2) z) := by
  have h := (hypergeometric_hasSum (a + 2) (b + 2) (c + 2) z hz).mul_left
    ((a * b / c) * ((a + 1) * (b + 1) / (c + 1)))
  have heq : (fun n : ℕ => ((a * b / c) * ((a + 1) * (b + 1) / (c + 1))) *
      (ordinaryHypergeometricCoefficient (a + 2) (b + 2) (c + 2) n * z ^ n)) =
      (fun n : ℕ => (n + 2 : ℝ) * (n + 1 : ℝ) *
        ordinaryHypergeometricCoefficient a b c (n + 2) * z ^ n) := by
    funext n
    rw [← mul_assoc, ← coefficient_shift_twice a b c hc n]
  rw [heq] at h
  exact h

lemma hasSum_power_shift {A : ℕ → ℝ} {z s : ℝ}
    (h : HasSum (fun n => A (n + 1) * z ^ n) s) :
    HasSum (fun n => A n * z ^ n) (A 0 + z * s) := by
  have ht := h.mul_left z
  have heq : (fun n : ℕ => z * (A (n + 1) * z ^ n)) =
      (fun n : ℕ => A (n + 1) * z ^ (n + 1)) := by
    funext n
    rw [pow_succ]
    ring
  rw [heq] at ht
  have hs := HasSum.sum_range_add (f := fun n : ℕ => A n * z ^ n) (k := 1) ht
  simpa only [Finset.sum_range_one, pow_zero, mul_one] using! hs

end OMA.GegenbauerPreparation


namespace OMA.GegenbauerPreparation

lemma hypergeometric_ode_series (a b c z : ℝ) (hc : 0 < c) (hz : |z| < 1) :
    z * (1 - z) * ((a * b / c) * ((a + 1) * (b + 1) / (c + 1)) *
      ordinaryHypergeometric (a + 2) (b + 2) (c + 2) z) +
      (c - (a + b + 1) * z) * ((a * b / c) *
        ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) -
      a * b * ordinaryHypergeometric a b c z = 0 := by
  let A := ordinaryHypergeometricCoefficient a b c
  let Y := ordinaryHypergeometric a b c z
  let V := (a * b / c) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z
  let W := (a * b / c) * ((a + 1) * (b + 1) / (c + 1)) *
    ordinaryHypergeometric (a + 2) (b + 2) (c + 2) z
  have h0 : HasSum (fun n : ℕ => A n * z ^ n) Y := hypergeometric_hasSum a b c z hz
  have h1 : HasSum (fun n : ℕ => (n + 1 : ℝ) * A (n + 1) * z ^ n) V :=
    hypergeometric_derivative_hasSum a b c z hc hz
  have h2 : HasSum (fun n : ℕ => (n + 2 : ℝ) * (n + 1 : ℝ) * A (n + 2) * z ^ n) W :=
    hypergeometric_second_hasSum a b c z hc hz
  have hZV : HasSum (fun n : ℕ => (n : ℝ) * A n * z ^ n) (z * V) := by
    have h := hasSum_power_shift (A := fun n : ℕ => (n : ℝ) * A n) (z := z) (s := V)
      (by simpa only [Nat.cast_add, Nat.cast_one] using! h1)
    simpa only [Nat.cast_zero, zero_mul, zero_add] using! h
  have hZW : HasSum (fun n : ℕ => (n : ℝ) * (n + 1 : ℝ) * A (n + 1) * z ^ n) (z * W) := by
    have hi : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
        ((n + 1 : ℕ) + 1 : ℝ) * A (n + 1 + 1) * z ^ n) W := by
      convert! h2 using 1
      funext n
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show n + 1 + 1 = n + 2 by omega]
      ring
    have h := hasSum_power_shift (A := fun n : ℕ => (n : ℝ) * (n + 1 : ℝ) * A (n + 1))
      (z := z) (s := W) hi
    simpa only [Nat.cast_zero, zero_mul, zero_add] using! h
  have hZZW : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * A n * z ^ n) (z * (z * W)) := by
    have hi : HasSum (fun n : ℕ => (n + 1 : ℝ) * ((n + 1 : ℝ) - 1) * A (n + 1) * z ^ n) (z * W) := by
      convert! hZW using 1
      funext n
      ring
    have h := hasSum_power_shift (A := fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * A n)
      (z := z) (s := z * W) (by simpa only [Nat.cast_add, Nat.cast_one] using! hi)
    simpa only [Nat.cast_zero, zero_mul, zero_add] using! h
  have hL := (h1.mul_left c).add hZW
  have hR := ((h0.mul_left (a * b)).add (hZV.mul_left (a + b + 1))).add hZZW
  have heq : (fun n : ℕ => c * ((n + 1 : ℝ) * A (n + 1) * z ^ n) +
      (n : ℝ) * (n + 1 : ℝ) * A (n + 1) * z ^ n) =
      (fun n : ℕ => (a * b * (A n * z ^ n) +
        (a + b + 1) * ((n : ℝ) * A n * z ^ n)) +
        (n : ℝ) * ((n : ℝ) - 1) * A n * z ^ n) := by
    funext n
    have hr := coefficient_recurrence a b c hc n
    simp only [Nat.cast_add, Nat.cast_one] at hr
    change (n + 1 : ℝ) * (c + n) * A (n + 1) = (a + n) * (b + n) * A n at hr
    calc
      _ = ((n + 1 : ℝ) * (c + n) * A (n + 1)) * z ^ n := by ring
      _ = ((a + n) * (b + n) * A n) * z ^ n := by rw [hr]
      _ = _ := by ring
  rw [heq] at hL
  have hvalue := hL.unique hR
  change z * (1 - z) * W + (c - (a + b + 1) * z) * V - a * b * Y = 0
  nlinarith [hvalue]

end OMA.GegenbauerPreparation


open Set Filter
open scoped Topology

namespace OMA.GegenbauerPreparation

lemma hasDerivAt_hypergeometric_deriv (a b c z : ℝ) (hc : 0 < c) (hz : |z| < 1) :
    HasDerivAt (deriv (ordinaryHypergeometric a b c))
      ((a * b / c) * ((a + 1) * (b + 1) / (c + 1)) *
        ordinaryHypergeometric (a + 2) (b + 2) (c + 2) z) z := by
  have h := (hasDerivAt_hypergeometric (a + 1) (b + 1) (c + 1) z (by linarith) hz).const_mul (a * b / c)
  have heq : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 z]
      (fun x => (a * b / c) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x) := by
    have hn : ∀ᶠ x in 𝓝 z, |x| < 1 := (isOpen_lt continuous_abs continuous_const).mem_nhds hz
    filter_upwards [hn] with x hx
    exact (hasDerivAt_hypergeometric a b c x hc hx).deriv
  have ha : a + 1 + 1 = a + 2 := by ring
  have hb : b + 1 + 1 = b + 2 := by ring
  have hc2 : c + 1 + 1 = c + 2 := by ring
  rw [ha, hb, hc2] at h
  convert! h.congr_of_eventuallyEq heq using 1 <;> ring

lemma hypergeometric_differential_equation (a b c z : ℝ) (hc : 0 < c) (hz : |z| < 1) :
    z * (1 - z) * deriv (deriv (ordinaryHypergeometric a b c)) z +
      (c - (a + b + 1) * z) * deriv (ordinaryHypergeometric a b c) z -
      a * b * ordinaryHypergeometric a b c z = 0 := by
  rw [(hasDerivAt_hypergeometric a b c z hc hz).deriv,
    (hasDerivAt_hypergeometric_deriv a b c z hc hz).deriv]
  exact hypergeometric_ode_series a b c z hc hz

noncomputable def gegenbauerVelocity (ℓ ν x : ℝ) : ℝ :=
  (-1 / 2 : ℝ) * deriv (ordinaryHypergeometric (-ν) (2 * ℓ + ν) (ℓ + 1 / 2)) ((1 - x) / 2)

noncomputable def gegenbauerAcceleration (ℓ ν x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * deriv (deriv (ordinaryHypergeometric (-ν) (2 * ℓ + ν) (ℓ + 1 / 2))) ((1 - x) / 2)

lemma gegenbauer_argument_inside {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 3) : |(1 - x) / 2| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

lemma hasDerivAt_gegenbauer {ℓ ν x : ℝ} (hl : 0 ≤ ℓ) (hx : x ∈ Ioo (-1 : ℝ) 3) :
    HasDerivAt (OMA.S_mo_496065.gegenbauer ℓ ν) (gegenbauerVelocity ℓ ν x) x := by
  have h := (hasDerivAt_hypergeometric (-ν) (2 * ℓ + ν) (ℓ + 1 / 2) ((1 - x) / 2)
    (by linarith) (gegenbauer_argument_inside hx))
  have hz : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-1 / 2) x := by
    convert! ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).div_const 2 using 1 <;> norm_num
  have hd := h.comp x hz
  change HasDerivAt (OMA.S_mo_496065.gegenbauer ℓ ν) _ x at hd
  unfold gegenbauerVelocity
  rw [h.deriv]
  convert! hd using 1 <;> ring

lemma hasDerivAt_gegenbauerVelocity {ℓ ν x : ℝ} (hl : 0 ≤ ℓ) (hx : x ∈ Ioo (-1 : ℝ) 3) :
    HasDerivAt (gegenbauerVelocity ℓ ν) (gegenbauerAcceleration ℓ ν x) x := by
  have h := hasDerivAt_hypergeometric_deriv (-ν) (2 * ℓ + ν) (ℓ + 1 / 2) ((1 - x) / 2)
    (by linarith) (gegenbauer_argument_inside hx)
  have hz : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-1 / 2) x := by
    convert! ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).div_const 2 using 1 <;> norm_num
  have hd := (h.comp x hz).const_mul (-1 / 2 : ℝ)
  change HasDerivAt (gegenbauerVelocity ℓ ν) _ x at hd
  unfold gegenbauerAcceleration
  rw [h.deriv]
  convert! hd using 1 <;> ring

lemma gegenbauer_differential_equation {ℓ ν x : ℝ} (hl : 0 ≤ ℓ) (hx : x ∈ Ioo (-1 : ℝ) 3) :
    (1 - x ^ 2) * gegenbauerAcceleration ℓ ν x -
      (2 * ℓ + 1) * x * gegenbauerVelocity ℓ ν x +
      ν * (2 * ℓ + ν) * OMA.S_mo_496065.gegenbauer ℓ ν x = 0 := by
  have h := hypergeometric_differential_equation (-ν) (2 * ℓ + ν) (ℓ + 1 / 2) ((1 - x) / 2)
    (by linarith) (gegenbauer_argument_inside hx)
  unfold gegenbauerAcceleration gegenbauerVelocity OMA.S_mo_496065.gegenbauer
  convert! h using 1 <;> ring

end OMA.GegenbauerPreparation


open Set

namespace OMA.GegenbauerPreparation

lemma hypergeometric_first_zero (b c z : ℝ) : ordinaryHypergeometric (0 : ℝ) b c z = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [ascPochhammer_eval_zero, hn]

lemma gegenbauer_zero_degree (ℓ x : ℝ) : OMA.S_mo_496065.gegenbauer ℓ 0 x = 1 := by
  simp only [OMA.S_mo_496065.gegenbauer, neg_zero]
  exact hypergeometric_first_zero _ _ _

lemma gegenbauer_bound_positive_half {ℓ ν : ℝ} (hl : 0 ≤ ℓ) (hn : 0 ≤ ν) :
    ∀ x ∈ Icc (0 : ℝ) 1, |OMA.S_mo_496065.gegenbauer ℓ ν x| ≤ 1 := by
  by_cases hn0 : ν = 0
  · subst ν
    simp only [gegenbauer_zero_degree, abs_one, le_refl, implies_true]
  have hk : 0 < ν * (2 * ℓ + ν) := mul_pos (lt_of_le_of_ne hn (Ne.symm hn0)) (by positivity)
  have hemb : ∀ x ∈ Icc (0 : ℝ) 1, x ∈ Ioo (-1 : ℝ) 3 := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  apply ode_sonin_bound_positive_half hl hk
    (y := OMA.S_mo_496065.gegenbauer ℓ ν) (v := gegenbauerVelocity ℓ ν)
  · intro x hx
    exact (hasDerivAt_gegenbauer hl (hemb x hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact (hasDerivAt_gegenbauerVelocity hl (hemb x hx)).continuousAt.continuousWithinAt
  · exact normalized_at_one ℓ ν
  · intro x hx
    exact hasDerivAt_gegenbauer hl (hemb x ⟨hx.1.le, hx.2.le⟩)
  · intro x hx
    refine ⟨gegenbauerAcceleration ℓ ν x, ?_, ?_⟩
    · exact hasDerivAt_gegenbauerVelocity hl (hemb x ⟨hx.1.le, hx.2.le⟩)
    · exact gegenbauer_differential_equation hl (hemb x ⟨hx.1.le, hx.2.le⟩)

end OMA.GegenbauerPreparation


open Set

namespace OMA.GegenbauerPreparation

lemma ascPochhammer_nonneg_real (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, ascPochhammer_eval_zero]
    split <;> norm_num
  · exact (ascPochhammer_pos n a h).le

lemma hypergeometric_nonneg {a b c z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hz : 0 ≤ z) : 0 ≤ ordinaryHypergeometric a b c z := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  apply tsum_nonneg
  intro n
  have hpa := ascPochhammer_nonneg_real n ha
  have hpb := ascPochhammer_nonneg_real n hb
  have hpc := ascPochhammer_nonneg_real n hc
  simp only [smul_eq_mul]
  positivity

lemma gegenbauerVelocity_nonneg_small_degree {ℓ ν x : ℝ}
    (hl : 0 ≤ ℓ) (hn : ν ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioc (-1 : ℝ) 1) :
    0 ≤ gegenbauerVelocity ℓ ν x := by
  unfold gegenbauerVelocity
  rw [(hasDerivAt_hypergeometric (-ν) (2 * ℓ + ν) (ℓ + 1 / 2) ((1 - x) / 2)
    (by linarith) (gegenbauer_argument_inside ⟨hx.1, by linarith [hx.2]⟩)).deriv]
  have hh : 0 ≤ ordinaryHypergeometric (-ν + 1) (2 * ℓ + ν + 1)
      (ℓ + 1 / 2 + 1) ((1 - x) / 2) :=
    hypergeometric_nonneg (by linarith [hn.2]) (by linarith [hn.1]) (by linarith) (by linarith [hx.2])
  have hk : 0 ≤ ν * (2 * ℓ + ν) / (ℓ + 1 / 2) :=
    div_nonneg (mul_nonneg hn.1 (by linarith [hn.1])) (by linarith)
  have he : (-ν * (2 * ℓ + ν) / (ℓ + 1 / 2)) =
      -(ν * (2 * ℓ + ν) / (ℓ + 1 / 2)) := by ring
  rw [he]
  nlinarith [mul_nonneg hk hh]

lemma gegenbauer_monotone_small_degree {ℓ ν : ℝ}
    (hl : 0 ≤ ℓ) (hn : ν ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (OMA.S_mo_496065.gegenbauer ℓ ν) (Ioc (-1 : ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc (-1) 1)
    (f' := gegenbauerVelocity ℓ ν)
  · intro x hx
    exact (hasDerivAt_gegenbauer hl ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_gegenbauer hl ⟨hx.1, by linarith [hx.2]⟩).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact gegenbauerVelocity_nonneg_small_degree hl hn ⟨hx.1, hx.2.le⟩

lemma gegenbauer_greatest_small_degree {ℓ ν : ℝ}
    (hl : 0 ≤ ℓ) (hn : ν ∈ Icc (0 : ℝ) 1) :
    IsGreatest (OMA.S_mo_496065.gegenbauer ℓ ν '' Ioc (-1 : ℝ) 1) 1 := by
  constructor
  · exact ⟨1, by simp, normalized_at_one ℓ ν⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := gegenbauer_monotone_small_degree hl hn hx (show (1 : ℝ) ∈ Ioc (-1) 1 by simp) hx.2
    simpa only [normalized_at_one] using h

end OMA.GegenbauerPreparation


open Set

namespace OMA.GegenbauerPreparation

lemma exact_main_iff_negative_half :
    (type_of% @OMA.S_mo_496065.main) ↔
    ∀ ℓ : ℝ, 0 ≤ ℓ → ∀ m : ℕ, ∀ ν : ℝ,
      ν ∈ Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 1) →
        ∀ x ∈ Ioo (-1 : ℝ) 0, OMA.S_mo_496065.gegenbauer ℓ ν x ≤ 1 := by
  constructor
  · intro h ℓ hl m ν hn x hx
    have hg := (h ℓ hl m ν hn).2.2
    exact hg ⟨x, ⟨hx.1, by linarith [hx.2]⟩, rfl⟩
  · intro h ℓ hl m ν hn
    refine ⟨normalized_at_one ℓ ν, ?_⟩
    constructor
    · exact ⟨1, by simp, normalized_at_one ℓ ν⟩
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hx0 : x < 0
      · exact h ℓ hl m ν hn x ⟨hx.1, hx0⟩
      · have hv : 0 ≤ ν := by
          have hm : (0 : ℝ) ≤ m := by positivity
          linarith [hn.1]
        exact (le_abs_self _).trans (gegenbauer_bound_positive_half hl hv x ⟨by linarith, hx.2⟩)

end OMA.GegenbauerPreparation


open Set MeasureTheory

namespace OMA.GegenbauerPreparation

lemma laplace_base_norm_le_one {x t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖(⟨x, Real.sqrt (1 - x ^ 2) * t⟩ : ℂ)‖ ≤ 1 := by
  have hsq : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt := Real.sq_sqrt hsq
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hn := Complex.sq_norm (⟨x, Real.sqrt (1 - x ^ 2) * t⟩ : ℂ)
  simp only [Complex.normSq_apply] at hn
  have hprod : (Real.sqrt (1 - x ^ 2) * t) ^ 2 ≤ 1 - x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht2 hsq]
  nlinarith [norm_nonneg (⟨x, Real.sqrt (1 - x ^ 2) * t⟩ : ℂ)]

lemma laplace_cpow_norm_le_one {x t ν : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hn : 0 ≤ ν) :
    ‖((⟨x, Real.sqrt (1 - x ^ 2) * t⟩ : ℂ) ^ (ν : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_cpow_real]
  exact Real.rpow_le_one (norm_nonneg _) (laplace_base_norm_le_one hx ht) hn

noncomputable def laplaceAverage (μ : Measure ℝ) (ν x : ℝ) : ℝ :=
  ∫ t, (((⟨x, Real.sqrt (1 - x ^ 2) * t⟩ : ℂ) ^ (ν : ℂ)).re) ∂μ

lemma laplaceAverage_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) {x ν : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hn : 0 ≤ ν) : laplaceAverage μ ν x ≤ 1 := by
  have hpow : Measurable (fun z : ℂ => z ^ (ν : ℂ)) := by
    simp only [Complex.cpow_def]
    apply Measurable.ite (by measurability) measurable_const
    exact Complex.measurable_exp.comp (Complex.measurable_log.mul_const _)
  have hbase : Measurable (fun t : ℝ => (⟨x, Real.sqrt (1 - x ^ 2) * t⟩ : ℂ)) := by
    have heq : (fun t : ℝ => (⟨x, Real.sqrt (1 - x ^ 2) * t⟩ : ℂ)) =
        (fun t : ℝ => (x : ℂ) + ((Real.sqrt (1 - x ^ 2) * t : ℝ) : ℂ) * Complex.I) := by
      funext t
      apply Complex.ext <;> simp
    rw [heq]
    fun_prop
  have hm : AEStronglyMeasurable
      (fun t : ℝ => ((⟨x, Real.sqrt (1 - x ^ 2) * t⟩ : ℂ) ^ (ν : ℂ)).re) μ := by
    exact (Complex.measurable_re.comp (hpow.comp hbase)).aestronglyMeasurable
  have hb : ∀ᵐ t ∂μ,
      ‖((⟨x, Real.sqrt (1 - x ^ 2) * t⟩ : ℂ) ^ (ν : ℂ)).re‖ ≤ 1 := by
    filter_upwards [hs] with t ht
    exact (Complex.abs_re_le_norm _).trans (laplace_cpow_norm_le_one hx ht hn)
  have hi := Integrable.of_bound hm 1 hb
  have hle := integral_mono_ae hi (integrable_const (1 : ℝ))
    (hb.mono fun t ht => (le_abs_self _).trans ht)
  simpa only [laplaceAverage, integral_const, probReal_univ, smul_eq_mul, one_mul] using hle

lemma gegenbauer_le_one_of_corrected_laplace {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) {ℓ ν x B : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hn : 0 ≤ ν) (hB : 0 ≤ B)
    (hsin : 0 ≤ Real.sin (Real.pi * ν))
    (hrep : OMA.S_mo_496065.gegenbauer ℓ ν x = laplaceAverage μ ν x - Real.sin (Real.pi * ν) * B) :
    OMA.S_mo_496065.gegenbauer ℓ ν x ≤ 1 := by
  rw [hrep]
  exact (sub_le_self _ (mul_nonneg hsin hB)).trans (laplaceAverage_le_one hs hx hn)

lemma sin_nonneg_degree_interval {m : ℕ} {ν : ℝ}
    (hn : ν ∈ Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 1)) :
    0 ≤ Real.sin (Real.pi * ν) := by
  have heq : Real.pi * ν = Real.pi * (ν - 2 * m) + m * (2 * Real.pi) := by ring
  rw [heq, Real.sin_add_nat_mul_two_pi]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg Real.pi_pos.le (by linarith [hn.1])
  · nlinarith [hn.2, Real.pi_pos]

noncomputable def laplaceNormalizingConstant (ℓ : ℝ) : ℝ :=
  Real.Gamma (ℓ + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma ℓ)

noncomputable def laplaceBranchCorrection (ℓ ν x : ℝ) : ℝ :=
  (2 * laplaceNormalizingConstant ℓ / Real.sqrt (1 - x ^ 2)) *
    ∫ u in (0 : ℝ)..(-x), u ^ ν *
      (1 + (x + u) ^ 2 / (1 - x ^ 2)) ^ (ℓ - 1)

lemma laplaceBranchCorrection_nonneg {ℓ ν x : ℝ} (hl : 0 < ℓ)
    (hx : x ∈ Ioo (-1 : ℝ) 0) : 0 ≤ laplaceBranchCorrection ℓ ν x := by
  unfold laplaceBranchCorrection laplaceNormalizingConstant
  apply mul_nonneg
  · have hg1 := Real.Gamma_pos_of_pos (show 0 < ℓ + 1 / 2 by linarith)
    have hg2 := Real.Gamma_pos_of_pos hl
    have hpi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  · apply intervalIntegral.integral_nonneg (by linarith [hx.2])
    intro u hu
    apply mul_nonneg
    · exact Real.rpow_nonneg hu.1 ν
    · apply Real.rpow_nonneg
      have hd : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      exact le_trans (by norm_num) (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hd))

end OMA.GegenbauerPreparation


open Set MeasureTheory ProbabilityTheory

namespace OMA.GegenbauerPreparation

noncomputable def gegenbauerLaplaceMeasure (ℓ : ℝ) : Measure ℝ :=
  (betaMeasure ℓ ℓ).map (fun u : ℝ => 2 * u - 1)

lemma betaMeasure_ae_Ioo (α β : ℝ) : ∀ᵐ u ∂betaMeasure α β, u ∈ Ioo (0 : ℝ) 1 := by
  have hm : Measurable (betaPDF α β) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal α β)
  rw [betaMeasure, ae_withDensity_iff hm]
  filter_upwards [] with u
  intro hu
  by_contra hn
  exact hu (by simp only [betaPDF, betaPDFReal, show ¬(0 < u ∧ u < 1) from hn,
    if_false, ENNReal.ofReal_zero])

lemma gegenbauerLaplaceMeasure_probability {ℓ : ℝ} (hl : 0 < ℓ) :
    IsProbabilityMeasure (gegenbauerLaplaceMeasure ℓ) := by
  letI := isProbabilityMeasureBeta hl hl
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma gegenbauerLaplaceMeasure_support (ℓ : ℝ) :
    ∀ᵐ t ∂gegenbauerLaplaceMeasure ℓ, t ∈ Icc (-1 : ℝ) 1 := by
  unfold gegenbauerLaplaceMeasure
  apply (ae_map_iff (by fun_prop) (show MeasurableSet {t : ℝ | t ∈ Icc (-1 : ℝ) 1} from measurableSet_Icc)).mpr
  filter_upwards [betaMeasure_ae_Ioo ℓ ℓ] with u hu
  constructor <;> linarith [hu.1, hu.2]

lemma gegenbauer_negative_bound_of_laplace_identity {ℓ ν x : ℝ} {m : ℕ}
    (hl : 0 < ℓ) (hn : ν ∈ Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 1))
    (hx : x ∈ Ioo (-1 : ℝ) 0)
    (hrep : OMA.S_mo_496065.gegenbauer ℓ ν x =
      laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x -
        Real.sin (Real.pi * ν) * laplaceBranchCorrection ℓ ν x) :
    OMA.S_mo_496065.gegenbauer ℓ ν x ≤ 1 := by
  letI := gegenbauerLaplaceMeasure_probability hl
  have hν : 0 ≤ ν := by
    have hm : (0 : ℝ) ≤ m := by positivity
    linarith [hn.1]
  exact gegenbauer_le_one_of_corrected_laplace (gegenbauerLaplaceMeasure_support ℓ)
    ⟨hx.1.le, by linarith [hx.2]⟩ hν (laplaceBranchCorrection_nonneg hl hx)
    (sin_nonneg_degree_interval hn) hrep

end OMA.GegenbauerPreparation


open Set

namespace OMA.GegenbauerPreparation

lemma oscillator_zero_on_interval {a b ω : ℝ} (hω : ω ≠ 0) {u v : ℝ → ℝ}
    (hzero : (0 : ℝ) ∈ Ioo a b) (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hu : ∀ x ∈ Ioo a b, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Ioo a b, HasDerivAt v (-(ω ^ 2) * u x) x) :
    ∀ x ∈ Ioo a b, u x = 0 := by
  let E := fun x => ω ^ 2 * u x ^ 2 + v x ^ 2
  have hd : ∀ x ∈ Ioo a b, HasDerivAt E 0 x := by
    intro x hx
    have h := ((hu x hx).pow 2).const_mul (ω ^ 2) |>.add ((hv x hx).pow 2)
    change HasDerivAt E _ x at h
    convert! h using 1 <;> ring
  intro x hx
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hx hzero
  have he0 : E 0 = 0 := by simp [E, hu0, hv0]
  rw [he0] at he
  dsimp [E] at he
  have hw : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  have hu2 : u x ^ 2 ≤ 0 := (mul_le_mul_iff_right₀ hw).mp (by nlinarith [sq_nonneg (v x)])
  nlinarith [sq_nonneg (u x)]

lemma cos_argument_inside {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Real.cos θ ∈ Ioo (-1 : ℝ) 3 := by
  have ha : |θ| < Real.pi := abs_lt.mpr hθ
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) le_rfl ha
  simp only [Real.cos_pi, Real.cos_abs] at hc
  exact ⟨hc, (Real.cos_le_one θ).trans_lt (by norm_num)⟩

noncomputable def angularGegenbauer (ν θ : ℝ) : ℝ :=
  OMA.S_mo_496065.gegenbauer 0 ν (Real.cos θ)

noncomputable def angularGegenbauerVelocity (ν θ : ℝ) : ℝ :=
  -Real.sin θ * gegenbauerVelocity 0 ν (Real.cos θ)

lemma hasDerivAt_angularGegenbauer {ν θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt (angularGegenbauer ν) (angularGegenbauerVelocity ν θ) θ := by
  have h := (hasDerivAt_gegenbauer (ℓ := 0) (ν := ν) (by norm_num) (cos_argument_inside hθ)).comp θ
    (Real.hasDerivAt_cos θ)
  change HasDerivAt (angularGegenbauer ν) _ θ at h
  convert! h using 1 <;> simp only [angularGegenbauerVelocity] <;> ring

lemma hasDerivAt_angularGegenbauerVelocity {ν θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt (angularGegenbauerVelocity ν) (-(ν ^ 2) * angularGegenbauer ν θ) θ := by
  have hv := (hasDerivAt_gegenbauerVelocity (ℓ := 0) (ν := ν) (by norm_num)
    (cos_argument_inside hθ)).comp θ (Real.hasDerivAt_cos θ)
  have h := (Real.hasDerivAt_sin θ).neg.mul hv
  change HasDerivAt (angularGegenbauerVelocity ν) _ θ at h
  have ho := gegenbauer_differential_equation (ℓ := 0) (ν := ν) (by norm_num) (cos_argument_inside hθ)
  have hs := Real.sin_sq_add_cos_sq θ
  have he : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  convert! h using 1
  unfold angularGegenbauer
  dsimp only [Function.comp_apply, Pi.neg_apply]
  simp only [mul_zero, zero_add, one_mul] at ho
  rw [show (-Real.cos θ * gegenbauerVelocity 0 ν (Real.cos θ) +
      -Real.sin θ * (gegenbauerAcceleration 0 ν (Real.cos θ) * -Real.sin θ)) =
      (Real.sin θ ^ 2 * gegenbauerAcceleration 0 ν (Real.cos θ) -
      Real.cos θ * gegenbauerVelocity 0 ν (Real.cos θ)) by ring, he]
  nlinarith [ho]

lemma gegenbauer_zero_order_cos (ν x : ℝ) (hx : x ∈ Ioc (-1 : ℝ) 1) :
    OMA.S_mo_496065.gegenbauer 0 ν x = Real.cos (ν * Real.arccos x) := by
  by_cases hn : ν = 0
  · subst ν
    simp [gegenbauer_zero_degree]
  let u := fun θ => angularGegenbauer ν θ - Real.cos (ν * θ)
  let v := fun θ => angularGegenbauerVelocity ν θ + ν * Real.sin (ν * θ)
  have hu0 : u 0 = 0 := by simp [u, angularGegenbauer, normalized_at_one]
  have hv0 : v 0 = 0 := by simp [v, angularGegenbauerVelocity]
  have hu : ∀ θ ∈ Ioo (-Real.pi) Real.pi, HasDerivAt u (v θ) θ := by
    intro θ hθ
    have h := (hasDerivAt_angularGegenbauer (ν := ν) hθ).sub ((Real.hasDerivAt_cos (ν * θ)).comp θ
      ((hasDerivAt_id θ).const_mul ν))
    change HasDerivAt u _ θ at h
    convert! h using 1 <;> dsimp [v] <;> ring
  have hv : ∀ θ ∈ Ioo (-Real.pi) Real.pi, HasDerivAt v (-(ν ^ 2) * u θ) θ := by
    intro θ hθ
    have h := (hasDerivAt_angularGegenbauerVelocity (ν := ν) hθ).add
      (((Real.hasDerivAt_sin (ν * θ)).comp θ ((hasDerivAt_id θ).const_mul ν)).const_mul ν)
    change HasDerivAt v _ θ at h
    convert! h using 1 <;> dsimp [u] <;> ring
  have hzero : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := by constructor <;> linarith [Real.pi_pos]
  have hθ : Real.arccos x ∈ Ioo (-Real.pi) Real.pi := by
    constructor
    · linarith [Real.arccos_nonneg x, Real.pi_pos]
    · exact Real.arccos_lt_pi.mpr hx.1
  have he := oscillator_zero_on_interval hn hzero hu0 hv0 hu hv (Real.arccos x) hθ
  dsimp [u, angularGegenbauer] at he
  rw [Real.cos_arccos hx.1.le hx.2] at he
  linarith

lemma gegenbauer_zero_order_greatest (ν : ℝ) :
    IsGreatest (OMA.S_mo_496065.gegenbauer 0 ν '' Ioc (-1 : ℝ) 1) 1 := by
  constructor
  · exact ⟨1, by simp, normalized_at_one 0 ν⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [gegenbauer_zero_order_cos ν x hx]
    exact Real.cos_le_one _

end OMA.GegenbauerPreparation


open Set

namespace OMA.GegenbauerPreparation

lemma exact_main_of_corrected_laplace
    (hrep : ∀ ℓ : ℝ, 0 < ℓ → ∀ ν : ℝ, 0 ≤ ν → ∀ x ∈ Ioo (-1 : ℝ) 0,
      OMA.S_mo_496065.gegenbauer ℓ ν x =
        laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x -
          Real.sin (Real.pi * ν) * laplaceBranchCorrection ℓ ν x) :
    (type_of% @OMA.S_mo_496065.main) := by
  apply exact_main_iff_negative_half.mpr
  intro ℓ hl m ν hn x hx
  by_cases hl0 : ℓ = 0
  · subst ℓ
    rw [gegenbauer_zero_order_cos ν x ⟨hx.1, by linarith [hx.2]⟩]
    exact Real.cos_le_one _
  · have hν : 0 ≤ ν := by
      have hm : (0 : ℝ) ≤ m := by positivity
      linarith [hn.1]
    exact gegenbauer_negative_bound_of_laplace_identity (lt_of_le_of_ne hl (Ne.symm hl0)) hn hx
      (hrep ℓ (lt_of_le_of_ne hl (Ne.symm hl0)) ν hν x hx)

end OMA.GegenbauerPreparation


open Set

namespace OMA.GegenbauerPreparation

noncomputable def laplaceWeightBase (x : ℝ) (z : ℂ) : ℂ :=
  1 + (z - (x : ℂ)) ^ 2 / ((1 - x ^ 2 : ℝ) : ℂ)

noncomputable def laplaceContourKernel (ℓ ν x : ℝ) (z : ℂ) : ℂ :=
  z ^ (ν : ℂ) * laplaceWeightBase x z ^ ((ℓ - 1 : ℝ) : ℂ)

def laplaceUpperDomain (x : ℝ) : Set ℂ := {z | x < z.re ∧ 0 < z.im}

lemma laplaceUpperDomain_convex (x : ℝ) : Convex ℝ (laplaceUpperDomain x) :=
  (convex_halfSpace_re_gt x).inter (convex_halfSpace_im_gt 0)

lemma laplaceUpperDomain_isOpen (x : ℝ) : IsOpen (laplaceUpperDomain x) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

lemma laplaceWeightBase_im (x : ℝ) (z : ℂ) :
    (laplaceWeightBase x z).im = 2 * (z.re - x) * z.im / (1 - x ^ 2) := by
  simp only [laplaceWeightBase, Complex.add_im, Complex.one_im, zero_add,
    Complex.div_ofReal_im, pow_two, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

lemma laplaceWeightBase_mem_slitPlane {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ laplaceUpperDomain x) : laplaceWeightBase x z ∈ Complex.slitPlane := by
  apply Or.inr
  rw [laplaceWeightBase_im]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact (div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hz.1)) hz.2) hd).ne'

lemma laplaceContourKernel_differentiableOn {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (ℓ ν : ℝ) : DifferentiableOn ℂ (laplaceContourKernel ℓ ν x) (laplaceUpperDomain x) := by
  intro z hz
  have hz0 : z ∈ Complex.slitPlane := Or.inr hz.2.ne'
  have hp : DifferentiableAt ℂ (laplaceWeightBase x) z := by
    unfold laplaceWeightBase
    fun_prop
  exact ((differentiableAt_id.cpow_const (c := (ν : ℂ)) hz0).mul
    (hp.cpow_const (c := ((ℓ - 1 : ℝ) : ℂ)) (laplaceWeightBase_mem_slitPlane hx hz))).differentiableWithinAt

lemma laplaceContourKernel_upper_primitive {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (ℓ ν : ℝ) : ∃ F : ℂ → ℂ, ∀ z ∈ laplaceUpperDomain x,
      HasDerivAt F (laplaceContourKernel ℓ ν x z) z := by
  obtain ⟨F, hF⟩ := (laplaceUpperDomain_convex x).exists_forall_hasDerivWithinAt
    (laplaceContourKernel_differentiableOn hx ℓ ν)
  exact ⟨F, fun z hz => (hF z hz).hasDerivAt ((laplaceUpperDomain_isOpen x).mem_nhds hz)⟩

end OMA.GegenbauerPreparation


open Set MeasureTheory

namespace OMA.GegenbauerPreparation

lemma weighted_half_interval_ibp {ℓ : ℝ} (hl : 0 < ℓ) {g g' : ℝ → ℝ}
    (hgc : ContinuousOn g (Icc (0 : ℝ) 1))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hint : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (ℓ - 1) *
      ((1 - t ^ 2) * g' t - 2 * ℓ * t * g t)) volume 0 1) :
    (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ℓ - 1) *
      ((1 - t ^ 2) * g' t - 2 * ℓ * t * g t)) = -g 0 := by
  let F := fun t : ℝ => (1 - t ^ 2) ^ ℓ * g t
  have hc : ContinuousOn F (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.mul _ hgc
    exact (continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const (fun _ _ => Or.inr hl.le)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F
      ((1 - t ^ 2) ^ (ℓ - 1) * ((1 - t ^ 2) * g' t - 2 * ℓ * t * g t)) t := by
    intro t ht
    have hb : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hpow := ((hasDerivAt_const t 1).sub ((hasDerivAt_id t).pow 2)).rpow_const
      (p := ℓ) (Or.inl hb.ne')
    have h := hpow.mul (hgd t ht)
    change HasDerivAt F _ t at h
    have he : (1 - t ^ 2) ^ (ℓ - 1) * (1 - t ^ 2) = (1 - t ^ 2) ^ ℓ := by
      rw [Real.rpow_sub_one hb.ne']
      field_simp
    convert! h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, Pi.sub_apply, Pi.pow_apply, mul_one, zero_sub]
    rw [← he]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1) hc hd hint
  simpa only [F, one_pow, sub_self, Real.zero_rpow hl.ne', zero_mul, zero_pow two_ne_zero,
    sub_zero, Real.one_rpow, one_mul, zero_sub] using h

end OMA.GegenbauerPreparation


namespace OMA.GegenbauerPreparation

lemma harmonic_homogeneity_gegenbauer_algebra
    (ℓ ν x r t H Hx Hy Hxx Hxy Hyy : ℝ) (hr : r ≠ 0)
    (hs : r ^ 2 + x ^ 2 = 1)
    (hEuler : x * Hx + r * t * Hy = ν * H)
    (hEuler2 : x ^ 2 * Hxx + 2 * x * r * t * Hxy + (r * t) ^ 2 * Hyy = ν * (ν - 1) * H)
    (hHarm : Hxx + Hyy = 0) :
    r ^ 2 * Hxx - 2 * x * r * t * Hxy + x ^ 2 * t ^ 2 * Hyy - t / r * Hy -
      (2 * ℓ + 1) * x * Hx + (2 * ℓ + 1) * x ^ 2 * t / r * Hy +
      ν * (ν + 2 * ℓ) * H = -(1 - t ^ 2) * Hyy + 2 * ℓ * t / r * Hy := by
  field_simp [hr]
  linear_combination -r * hEuler2 - r * (2 * ℓ + 1) * hEuler + r * hHarm +
    (r * Hxx + r * t ^ 2 * Hyy + (2 * ℓ + 1) * t * Hy) * hs

end OMA.GegenbauerPreparation


open Set MeasureTheory

namespace OMA.GegenbauerPreparation

lemma gegenbauer_weight_intervalIntegrable {ℓ : ℝ} (hl : 0 < ℓ) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (ℓ - 1)) volume 0 1 := by
  have h0 : IntervalIntegrable (fun t : ℝ => t ^ (ℓ - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (ℓ - 1)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using h0.comp_sub_left 1 |>.symm
  have hc : ContinuousOn (fun t : ℝ => (1 + t) ^ (ℓ - 1)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    apply (continuousOn_const.add continuousOn_id).rpow_const
    intro t ht
    left
    change 1 + t ≠ 0
    linarith [ht.1]
  apply (h1.mul_continuousOn hc).congr_uIoo
  intro t ht
  rw [uIoo_of_le (by norm_num)] at ht
  change (1 - t) ^ (ℓ - 1) * (1 + t) ^ (ℓ - 1) = _
  rw [← Real.mul_rpow (by linarith [ht.2] : 0 ≤ 1 - t) (by linarith [ht.1] : 0 ≤ 1 + t)]
  congr 1
  ring

lemma weighted_half_interval_ibp_of_C1 {ℓ : ℝ} (hl : 0 < ℓ) {g g' : ℝ → ℝ}
    (hgc : ContinuousOn g (Icc (0 : ℝ) 1)) (hg'c : ContinuousOn g' (Icc (0 : ℝ) 1))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t) :
    (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ℓ - 1) *
      ((1 - t ^ 2) * g' t - 2 * ℓ * t * g t)) = -g 0 := by
  apply weighted_half_interval_ibp hl hgc hgd
  apply (gegenbauer_weight_intervalIntegrable hl).mul_continuousOn
  rw [uIcc_of_le (by norm_num)]
  exact ((continuousOn_const.sub (continuousOn_id.pow 2)).mul hg'c).sub
    (((continuousOn_const.mul continuousOn_id).mul hgc))

end OMA.GegenbauerPreparation


namespace OMA.GegenbauerPreparation

lemma hasDerivAt_complex_re {f : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hf : HasDerivAt f d t) : HasDerivAt (fun u => (f u).re) d.re t := by
  simpa only [Function.comp_apply, Complex.reCLM_apply] using!
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

noncomputable def powerFirst (ν : ℝ) (z : ℂ) : ℂ := (ν : ℂ) * z ^ ((ν : ℂ) - 1)
noncomputable def powerSecond (ν : ℝ) (z : ℂ) : ℂ :=
  (ν : ℂ) * ((ν : ℂ) - 1) * z ^ ((ν : ℂ) - 2)

lemma hasDerivAt_complex_powerFirst (ν : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (powerFirst ν) (powerSecond ν z) z := by
  have h := ((hasDerivAt_id z).cpow_const (c := ((ν : ℂ) - 1)) hz).const_mul (ν : ℂ)
  have he : powerSecond ν z = (ν : ℂ) * (((ν : ℂ) - 1) * id z ^ ((ν : ℂ) - 1 - 1) * 1) := by
    simp only [powerSecond, id_eq, mul_one]
    rw [show (ν : ℂ) - 1 - 1 = (ν : ℂ) - 2 by ring]
    ring
  rw [he]
  exact h

lemma complex_power_euler_first (ν : ℝ) {z : ℂ} (hz : z ≠ 0) :
    z * powerFirst ν z = (ν : ℂ) * z ^ (ν : ℂ) := by
  have h : z ^ ((ν : ℂ) - 1) * z = z ^ (ν : ℂ) := by
    calc
      _ = z ^ ((ν : ℂ) - 1) * z ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = z ^ (((ν : ℂ) - 1) + 1) := (Complex.cpow_add _ _ hz).symm
      _ = _ := by congr 1; ring
  unfold powerFirst
  calc
    _ = (ν : ℂ) * (z ^ ((ν : ℂ) - 1) * z) := by ring
    _ = _ := by rw [h]

lemma complex_power_euler_second (ν : ℝ) {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 * powerSecond ν z = (ν : ℂ) * ((ν : ℂ) - 1) * z ^ (ν : ℂ) := by
  have h : z ^ ((ν : ℂ) - 2) * z ^ 2 = z ^ (ν : ℂ) := by
    rw [← Complex.cpow_natCast z 2, ← Complex.cpow_add _ _ hz]
    congr 1
    norm_num
  unfold powerSecond
  rw [mul_comm (z ^ 2), mul_assoc, h]

lemma complex_power_harmonic_euler (ν x y : ℝ) (hz : (⟨x, y⟩ : ℂ) ≠ 0) :
    x * (powerFirst ν ⟨x,y⟩).re - y * (powerFirst ν ⟨x,y⟩).im =
      ν * ((⟨x,y⟩ : ℂ) ^ (ν : ℂ)).re := by
  have h := congrArg Complex.re (complex_power_euler_first ν hz)
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

lemma complex_power_harmonic_euler_second (ν x y : ℝ) (hz : (⟨x, y⟩ : ℂ) ≠ 0) :
    x ^ 2 * (powerSecond ν ⟨x,y⟩).re - 2*x*y*(powerSecond ν ⟨x,y⟩).im -
      y ^ 2 * (powerSecond ν ⟨x,y⟩).re =
      ν * (ν - 1) * ((⟨x,y⟩ : ℂ) ^ (ν : ℂ)).re := by
  have h := congrArg Complex.re (complex_power_euler_second ν hz)
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    sub_zero, mul_zero, zero_mul, sub_self, sub_zero] at h
  convert h using 1 <;> ring

noncomputable def harmonicPower (ν x y : ℝ) : ℝ :=
  (((x : ℂ) + Complex.I * (y : ℂ)) ^ (ν : ℂ)).re

lemma hasDerivAt_harmonicPower_x (ν x y : ℝ)
    (hz : (x : ℂ) + Complex.I * (y : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun u => harmonicPower ν u y)
      (powerFirst ν ((x : ℂ) + Complex.I * (y : ℂ))).re x := by
  have h := (((hasDerivAt_id (x : ℂ)).add_const (Complex.I * (y : ℂ))).cpow_const
    (c := (ν : ℂ)) hz).real_of_complex
  simpa only [harmonicPower, powerFirst, id_eq, mul_one] using! h

lemma hasDerivAt_harmonicPower_y (ν x y : ℝ)
    (hz : (x : ℂ) + Complex.I * (y : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (harmonicPower ν x)
      (powerFirst ν ((x : ℂ) + Complex.I * (y : ℂ)) * Complex.I).re y := by
  have h := ((((hasDerivAt_id (y : ℂ)).const_mul Complex.I).const_add (x : ℂ)).cpow_const
    (c := (ν : ℂ)) hz).real_of_complex
  simpa only [harmonicPower, powerFirst, id_eq, mul_one] using! h

lemma hasDerivAt_harmonicPower_xx (ν x y : ℝ)
    (hz : (x : ℂ) + Complex.I * (y : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℝ => (powerFirst ν ((u : ℂ) + Complex.I * (y : ℂ))).re)
      (powerSecond ν ((x : ℂ) + Complex.I * (y : ℂ))).re x := by
  have h := ((hasDerivAt_complex_powerFirst ν hz).comp (x : ℂ)
    ((hasDerivAt_id (x : ℂ)).add_const (Complex.I * (y : ℂ)))).real_of_complex
  simpa only [id_eq, mul_one] using! h

lemma hasDerivAt_harmonicPower_xy (ν x y : ℝ)
    (hz : (x : ℂ) + Complex.I * (y : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℝ => (powerFirst ν ((x : ℂ) + Complex.I * (u : ℂ))).re)
      (powerSecond ν ((x : ℂ) + Complex.I * (y : ℂ)) * Complex.I).re y := by
  have h := ((hasDerivAt_complex_powerFirst ν hz).comp (y : ℂ)
    (((hasDerivAt_id (y : ℂ)).const_mul Complex.I).const_add (x : ℂ))).real_of_complex
  simpa only [id_eq, mul_one] using! h

lemma hasDerivAt_harmonicPower_yy (ν x y : ℝ)
    (hz : (x : ℂ) + Complex.I * (y : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℝ =>
      (powerFirst ν ((x : ℂ) + Complex.I * (u : ℂ)) * Complex.I).re)
      (-(powerSecond ν ((x : ℂ) + Complex.I * (y : ℂ))).re) y := by
  have h := (((hasDerivAt_complex_powerFirst ν hz).comp (y : ℂ)
    (((hasDerivAt_id (y : ℂ)).const_mul Complex.I).const_add (x : ℂ))).mul_const
      Complex.I).real_of_complex
  simpa only [id_eq, mul_one, mul_assoc, Complex.I_mul_I, mul_neg_one,
    Complex.neg_re] using! h

lemma norm_powerFirst_le {ν : ℝ} (hn : 1 ≤ ν) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖powerFirst ν z‖ ≤ ν := by
  unfold powerFirst
  have he : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, he, Complex.norm_cpow_real,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ ν)]
  exact mul_le_of_le_one_right (by linarith) (Real.rpow_le_one (norm_nonneg _) hz (by linarith))

lemma norm_powerSecond_le {ν : ℝ} (hn : 2 ≤ ν) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖powerSecond ν z‖ ≤ ν * (ν - 1) := by
  unfold powerSecond
  have he1 : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; rfl
  have he2 : (ν : ℂ) - 2 = ((ν - 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, norm_mul, he1, he2,
    Complex.norm_cpow_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ ν),
    abs_of_nonneg (by linarith : 0 ≤ ν - 1)]
  exact mul_le_of_le_one_right (mul_nonneg (by linarith) (by linarith))
    (Real.rpow_le_one (norm_nonneg _) hz (by linarith))

lemma powerFirst_normal_at_negative {x : ℝ} (hx : x < 0) (ν : ℝ) :
    (powerFirst ν (x : ℂ) * Complex.I).re =
      ν * Real.sin (Real.pi * ν) * (-x) ^ (ν - 1) := by
  have he : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hpow := Complex.ofReal_cpow_of_nonpos hx.le (((ν - 1 : ℝ) : ℂ))
  rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (neg_nonneg.mpr hx.le)] at hpow
  unfold powerFirst
  rw [he, hpow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, mul_one, zero_sub,
    sub_zero, zero_add, add_zero, Complex.exp_im]
  rw [show Real.pi * (ν - 1) = Real.pi * ν - Real.pi by ring, Real.sin_sub]
  simp only [Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, sub_zero, Real.exp_zero]
  ring

lemma powerFirst_normal_at_nonneg {x : ℝ} (hx : 0 ≤ x) (ν : ℝ) :
    (powerFirst ν (x : ℂ) * Complex.I).re = 0 := by
  have he : (ν : ℂ)-1=((ν-1 : ℝ) : ℂ) := by push_cast; rfl
  have hp : powerFirst ν (x : ℂ)=((ν*x^(ν-1) : ℝ) : ℂ) := by
    unfold powerFirst
    rw [he, ← Complex.ofReal_cpow hx]
    push_cast
    rfl
  rw [hp]
  simp

end OMA.GegenbauerPreparation


open Set Filter Topology
namespace OMA.GegenbauerPreparation

lemma continuousOn_cpow_closed_upper {ν : ℝ} (hn : 0 < ν) :
    ContinuousOn (fun z : ℂ => z ^ (ν : ℂ)) {z | 0 ≤ z.im} := by
  intro z hz
  by_cases hs : z ∈ Complex.slitPlane
  · exact (continuousAt_cpow_const hs).continuousWithinAt
  by_cases h0 : z = 0
  · subst z
    exact (Complex.continuousAt_cpow_const_of_re_pos (z := 0) (w := (ν : ℂ)) (Or.inl (by simp)) hn).continuousWithinAt
  have him : z.im = 0 := by
    by_contra hh
    exact hs (Or.inr hh)
  have hre : z.re < 0 := by
    have hle : z.re ≤ 0 := le_of_not_gt (fun h => hs (Or.inl h))
    exact lt_of_le_of_ne hle (by intro he; apply h0; apply Complex.ext <;> simp_all)
  have hl := Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre him
  have hc := Complex.continuous_exp.continuousAt.comp_continuousWithinAt
    (hl.mul_const (ν : ℂ))
  apply hc.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds h0)] with w hw
    exact Complex.cpow_def_of_ne_zero hw _
  · exact Complex.cpow_def_of_ne_zero h0 _

lemma continuousOn_cpow_closed_upper_nonneg {ν : ℝ} (hn : 0 ≤ ν) :
    ContinuousOn (fun z : ℂ => z ^ (ν : ℂ)) {z | 0 ≤ z.im} := by
  rcases eq_or_lt_of_le hn with he | he
  · subst ν
    simpa only [Complex.ofReal_zero, Complex.cpow_zero] using
      (continuousOn_const : ContinuousOn (fun _ : ℂ => (1 : ℂ)) {z | 0 ≤ z.im})
  · exact continuousOn_cpow_closed_upper he

lemma continuousOn_powerFirst_closed_upper {ν : ℝ} (hn : 1 ≤ ν) :
    ContinuousOn (powerFirst ν) {z | 0 ≤ z.im} := by
  have he : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; rfl
  unfold powerFirst
  rw [he]
  exact continuousOn_const.mul (continuousOn_cpow_closed_upper_nonneg (by linarith))

lemma continuousOn_powerSecond_closed_upper {ν : ℝ} (hn : 2 ≤ ν) :
    ContinuousOn (powerSecond ν) {z | 0 ≤ z.im} := by
  have he : (ν : ℂ) - 2 = ((ν - 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold powerSecond
  rw [he]
  exact continuousOn_const.mul (continuousOn_cpow_closed_upper_nonneg (by linarith))

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

lemma weighted_gegenbauer_operator_integral {ℓ r A k : ℝ} (hl : 0 < ℓ)
    {f fx fxx g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hfx : ContinuousOn fx (Icc (0 : ℝ) 1))
    (hfxx : ContinuousOn fxx (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hg' : ContinuousOn g' (Icc (0 : ℝ) 1))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1-t^2)*g' t - 2*ℓ*t*g t = -r^2*fxx t + A*fx t - k*f t) :
    r^2 * (∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*fxx t) -
      A * (∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*fx t) +
      k * (∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*f t) = g 0 := by
  let w := fun t : ℝ => (1-t^2)^(ℓ-1)
  have hi := gegenbauer_weight_intervalIntegrable hl
  have hi0 := hi.mul_continuousOn (show ContinuousOn f (uIcc (0 : ℝ) 1) by simpa using hf)
  have hi1 := hi.mul_continuousOn (show ContinuousOn fx (uIcc (0 : ℝ) 1) by simpa using hfx)
  have hi2 := hi.mul_continuousOn (show ContinuousOn fxx (uIcc (0 : ℝ) 1) by simpa using hfxx)
  have heq : (∫ t in (0 : ℝ)..1, w t * ((1-t^2)*g' t - 2*ℓ*t*g t)) =
      ∫ t in (0 : ℝ)..1, (-r^2)*(w t*fxx t) + A*(w t*fx t) - k*(w t*f t) := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [uIoo_of_le (by norm_num)] at ht
    change w t * ((1-t^2)*g' t - 2*ℓ*t*g t) = _
    rw [he t ht]
    ring
  have hb := weighted_half_interval_ibp_of_C1 hl hg hg' hgd
  change (∫ t in (0 : ℝ)..1, w t * ((1-t^2)*g' t - 2*ℓ*t*g t)) = _ at hb
  rw [heq, intervalIntegral.integral_sub ((hi2.const_mul _).add (hi1.const_mul _)) (hi0.const_mul _),
    intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hb
  linarith

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

noncomputable def laplaceNormal (ν x r t : ℝ) : ℝ :=
  r * (powerFirst ν ((x : ℂ) + Complex.I * ((r*t : ℝ) : ℂ)) * Complex.I).re

noncomputable def laplaceNormalDerivative (ν x r t : ℝ) : ℝ :=
  -r^2 * (powerSecond ν ((x : ℂ) + Complex.I * ((r*t : ℝ) : ℂ))).re

lemma continuousOn_laplaceNormal {ν r : ℝ} (hn : 1 ≤ ν) (hr : 0 ≤ r) (x : ℝ) :
    ContinuousOn (laplaceNormal ν x r) (Icc (0 : ℝ) 1) := by
  have hb : ContinuousOn (fun t : ℝ => (x : ℂ) + Complex.I * ((r*t : ℝ) : ℂ)) (Icc (0 : ℝ) 1) := by
    fun_prop
  have hm : MapsTo (fun t : ℝ => (x : ℂ) + Complex.I * ((r*t : ℝ) : ℂ))
      (Icc (0 : ℝ) 1) {z : ℂ | 0 ≤ z.im} := by
    intro t ht
    simpa using mul_nonneg hr ht.1
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    (((continuousOn_powerFirst_closed_upper hn).comp hb hm).mul continuousOn_const))

lemma continuousOn_laplaceNormalDerivative {ν r : ℝ} (hn : 2 ≤ ν) (hr : 0 ≤ r) (x : ℝ) :
    ContinuousOn (laplaceNormalDerivative ν x r) (Icc (0 : ℝ) 1) := by
  have hb : ContinuousOn (fun t : ℝ => (x : ℂ) + Complex.I * ((r*t : ℝ) : ℂ)) (Icc (0 : ℝ) 1) := by
    fun_prop
  have hm : MapsTo (fun t : ℝ => (x : ℂ) + Complex.I * ((r*t : ℝ) : ℂ))
      (Icc (0 : ℝ) 1) {z : ℂ | 0 ≤ z.im} := by
    intro t ht
    simpa using mul_nonneg hr ht.1
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    ((continuousOn_powerSecond_closed_upper hn).comp hb hm))

lemma hasDerivAt_laplaceNormal {ν r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (laplaceNormal ν x r) (laplaceNormalDerivative ν x r t) t := by
  have hz : (x : ℂ) + Complex.I * ((r*t : ℝ) : ℂ) ∈ Complex.slitPlane := by
    right
    simpa using (mul_pos hr ht).ne'
  have h := (((hasDerivAt_harmonicPower_yy ν x (r*t) hz).comp t
    ((hasDerivAt_id t).const_mul r)).const_mul r)
  convert! h using 1
  simp only [laplaceNormalDerivative, id_eq]
  ring

lemma laplace_normal_weighted_ibp {ℓ ν r x : ℝ} (hl : 0 < ℓ) (hn : 2 ≤ ν)
    (hr : 0 < r) (hx : x < 0) :
    (∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1) *
      ((1-t^2)*laplaceNormalDerivative ν x r t - 2*ℓ*t*laplaceNormal ν x r t)) =
      -r * ν * Real.sin (Real.pi * ν) * (-x)^(ν-1) := by
  have h := weighted_half_interval_ibp_of_C1 hl
    (continuousOn_laplaceNormal (by linarith : 1 ≤ ν) hr.le x)
    (continuousOn_laplaceNormalDerivative hn hr.le x)
    (fun t ht => hasDerivAt_laplaceNormal hr ht.1 x)
  rw [h]
  simp only [laplaceNormal, mul_zero, Complex.ofReal_zero, mul_zero, add_zero]
  rw [powerFirst_normal_at_negative hx ν]
  ring

end OMA.GegenbauerPreparation


namespace OMA.GegenbauerPreparation

lemma hasDerivAt_real_complex_power {f : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hf : HasDerivAt f d t) (ν : ℝ) (hz : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun u => f u ^ (ν : ℂ)) (powerFirst ν (f t) * d) t := by
  have h := ((Complex.hasStrictDerivAt_cpow_const (c := (ν : ℂ)) hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hf
  change HasDerivAt ((fun z : ℂ => z ^ (ν : ℂ)) ∘ f)
    (d * ((ν : ℂ) * f t ^ ((ν : ℂ) - 1))) t at h
  simpa only [Function.comp_apply, powerFirst, mul_comm d] using! h


lemma hasDerivAt_real_powerFirst {f : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hf : HasDerivAt f d t) (ν : ℝ) (hz : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun u => powerFirst ν (f u)) (powerSecond ν (f t) * d) t := by
  have h := ((hasDerivAt_complex_powerFirst ν hz).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hf
  change HasDerivAt ((powerFirst ν) ∘ f) (d * powerSecond ν (f t)) t at h
  simpa only [Function.comp_apply, mul_comm d] using! h

end OMA.GegenbauerPreparation


open Set
namespace OMA.GegenbauerPreparation

lemma hasDerivAt_circle_sqrt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => Real.sqrt (1-u^2)) (-x / Real.sqrt (1-x^2)) x := by
  have hp : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
  have h := ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).pow 2)).sqrt hp.ne'
  convert! h using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one, zero_sub, Pi.sub_apply, Pi.pow_apply]
  field_simp [(Real.sqrt_pos.mpr hp).ne']

lemma hasDerivAt_circle_sqrt_derivative {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => -u / Real.sqrt (1-u^2))
      (-1 / (Real.sqrt (1-x^2))^3) x := by
  have hp : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
  have hr : Real.sqrt (1-x^2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hs := Real.sq_sqrt hp.le
  have h := (hasDerivAt_id x).neg.div (hasDerivAt_circle_sqrt hx) hr
  convert! h using 1
  simp only [Pi.neg_apply, id_eq]
  field_simp
  nlinarith

noncomputable def laplaceBase (x t : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * ((Real.sqrt (1-x^2)*t : ℝ) : ℂ)

noncomputable def laplaceBaseFirst (x t : ℝ) : ℂ :=
  1 + Complex.I * ((-x / Real.sqrt (1-x^2)*t : ℝ) : ℂ)

noncomputable def laplaceBaseSecond (x t : ℝ) : ℂ :=
  Complex.I * ((-t / (Real.sqrt (1-x^2))^3 : ℝ) : ℂ)

lemma hasDerivAt_laplaceBase {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => laplaceBase u t) (laplaceBaseFirst x t) x := by
  exact (hasDerivAt_id x).ofReal_comp.add
    (((hasDerivAt_circle_sqrt hx).mul_const t).ofReal_comp.const_mul Complex.I)

lemma hasDerivAt_laplaceBaseFirst {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => laplaceBaseFirst u t) (laplaceBaseSecond x t) x := by
  have h := (((hasDerivAt_circle_sqrt_derivative hx).mul_const t).ofReal_comp.const_mul Complex.I).const_add 1
  convert! h using 1
  simp only [laplaceBaseSecond, zero_add]
  congr 2
  push_cast
  ring

lemma laplaceBase_mem_slitPlane {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : 0 < t) :
    laplaceBase x t ∈ Complex.slitPlane := by
  right
  have hr : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2])
  simpa only [laplaceBase, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] using
    (mul_pos hr ht).ne'

lemma hasDerivAt_laplacePower_x {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (ht : 0 < t) (ν : ℝ) :
    HasDerivAt (fun u => (laplaceBase u t ^ (ν : ℂ)).re)
      (powerFirst ν (laplaceBase x t) * laplaceBaseFirst x t).re x := by
  exact hasDerivAt_complex_re (hasDerivAt_real_complex_power
    (hasDerivAt_laplaceBase hx t) ν (laplaceBase_mem_slitPlane hx ht))

lemma hasDerivAt_laplacePower_xx {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (ht : 0 < t) (ν : ℝ) :
    HasDerivAt (fun u => (powerFirst ν (laplaceBase u t) * laplaceBaseFirst u t).re)
      (powerSecond ν (laplaceBase x t) * laplaceBaseFirst x t * laplaceBaseFirst x t +
        powerFirst ν (laplaceBase x t) * laplaceBaseSecond x t).re x := by
  exact hasDerivAt_complex_re ((hasDerivAt_real_powerFirst
    (hasDerivAt_laplaceBase hx t) ν (laplaceBase_mem_slitPlane hx ht)).mul
    (hasDerivAt_laplaceBaseFirst hx t))

end OMA.GegenbauerPreparation


namespace OMA.GegenbauerPreparation

lemma complex_harmonic_gegenbauer_operator (ℓ ν x r t H : ℝ) (P Q : ℂ)
    (hr : r ≠ 0) (hs : r^2+x^2=1)
    (he : x*P.re-r*t*P.im=ν*H)
    (he2 : x^2*Q.re-2*x*r*t*Q.im-(r*t)^2*Q.re=ν*(ν-1)*H) :
    r^2 * (Q * (1 + Complex.I * ((-x/r*t : ℝ) : ℂ)) *
      (1 + Complex.I * ((-x/r*t : ℝ) : ℂ)) +
      P * (Complex.I * ((-t/r^3 : ℝ) : ℂ))).re -
      (2*ℓ+1)*x*(P*(1+Complex.I*((-x/r*t : ℝ) : ℂ))).re + ν*(ν+2*ℓ)*H =
      (1-t^2)*Q.re-2*ℓ*t/r*P.im := by
  have h := harmonic_homogeneity_gegenbauer_algebra ℓ ν x r t H P.re (-P.im)
    Q.re (-Q.im) (-Q.re) hr hs (by nlinarith [he]) (by nlinarith [he2]) (by ring)
  convert! h using 1 <;>
    (try simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]) <;> field_simp [hr] <;> ring

lemma laplace_power_pointwise_ode {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (ℓ ν t : ℝ) (hz : laplaceBase x t ≠ 0) :
    (1-x^2) * (powerSecond ν (laplaceBase x t) * laplaceBaseFirst x t * laplaceBaseFirst x t +
      powerFirst ν (laplaceBase x t) * laplaceBaseSecond x t).re -
      (2*ℓ+1)*x*(powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re +
      ν*(ν+2*ℓ)*(laplaceBase x t ^ (ν : ℂ)).re =
      (1-t^2)*(powerSecond ν (laplaceBase x t)).re -
      2*ℓ*t/Real.sqrt (1-x^2)*(powerFirst ν (laplaceBase x t)).im := by
  let r := Real.sqrt (1-x^2)
  have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hs : r^2+x^2=1 := by dsimp [r]; rw [Real.sq_sqrt hp.le]; ring
  have hz' : (⟨x,r*t⟩ : ℂ) = laplaceBase x t := by
    apply Complex.ext <;> simp [laplaceBase,r]
  have he := complex_power_harmonic_euler ν x (r*t) (by rw [hz']; exact hz)
  have he2 := complex_power_harmonic_euler_second ν x (r*t) (by rw [hz']; exact hz)
  rw [hz'] at he he2
  have h := complex_harmonic_gegenbauer_operator ℓ ν x r t
    (laplaceBase x t ^ (ν : ℂ)).re (powerFirst ν (laplaceBase x t))
    (powerSecond ν (laplaceBase x t)) hr hs (by nlinarith [he]) (by nlinarith [he2])
  have hr2 : r^2=1-x^2 := by linarith [hs]
  dsimp only [r] at h
  rw [Real.sq_sqrt hp.le] at h
  exact h

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

lemma hyperbolic_homogeneity_gegenbauer_algebra
    (ℓ ν x r t H Hx Hy Hxx Hxy Hyy : ℝ) (hr : r ≠ 0)
    (hs : r ^ 2 + x ^ 2 = 1)
    (hEuler : x * Hx + r * t * Hy = ν * H)
    (hEuler2 : x ^ 2 * Hxx + 2 * x * r * t * Hxy + (r * t) ^ 2 * Hyy = ν * (ν - 1) * H)
    (hWave : Hxx - Hyy = 0) :
    r ^ 2 * Hxx - 2 * x * r * t * Hxy + x ^ 2 * t ^ 2 * Hyy - t / r * Hy -
      (2 * ℓ + 1) * x * Hx + (2 * ℓ + 1) * x ^ 2 * t / r * Hy +
      ν * (ν + 2 * ℓ) * H = (1 + t ^ 2) * Hyy + 2 * ℓ * t / r * Hy := by
  field_simp [hr]
  linear_combination -r * hEuler2 - r * (2 * ℓ + 1) * hEuler + r * hWave +
    (r * Hxx + r * t ^ 2 * Hyy + (2 * ℓ + 1) * t * Hy) * hs

lemma hyperbolic_weighted_ibp (ℓ : ℝ) {a : ℝ} (ha : 0 ≤ a) {g g' : ℝ → ℝ}
    (hgc : ContinuousOn g (Icc (0 : ℝ) a))
    (hg'c : ContinuousOn g' (Icc (0 : ℝ) a))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) a, HasDerivAt g (g' t) t) :
    (∫ t in (0 : ℝ)..a, (1 + t ^ 2) ^ (ℓ - 1) *
      ((1 + t ^ 2) * g' t + 2 * ℓ * t * g t)) = (1+a^2)^ℓ*g a-g 0 := by
  let F := fun t : ℝ => (1+t^2)^ℓ*g t
  have hc : ContinuousOn F (Icc (0 : ℝ) a) := by
    exact ((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const
      (fun t _ => Or.inl (ne_of_gt (by positivity : 0 < 1+t^2)))).mul hgc
  have hd : ∀ t ∈ Ioo (0 : ℝ) a, HasDerivAt F
      ((1+t^2)^(ℓ-1)*((1+t^2)*g' t+2*ℓ*t*g t)) t := by
    intro t ht
    have hb : 0 < 1+t^2 := by positivity
    have h := (((hasDerivAt_const t 1).add ((hasDerivAt_id t).pow 2)).rpow_const
      (p := ℓ) (Or.inl hb.ne')).mul (hgd t ht)
    have he : (1+t^2)^(ℓ-1)*(1+t^2)=(1+t^2)^ℓ := by
      rw [Real.rpow_sub_one hb.ne']; field_simp
    convert! h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, Pi.add_apply, Pi.pow_apply,
      mul_one, zero_add]
    rw [← he]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1+t^2)^(ℓ-1)*
      ((1+t^2)*g' t+2*ℓ*t*g t)) volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact ((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const
      (fun t _ => Or.inl (ne_of_gt (by positivity : 0 < 1+t^2)))).mul
      (((continuousOn_const.add (continuousOn_id.pow 2)).mul hg'c).add
        ((continuousOn_const.mul continuousOn_id).mul hgc))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hc hd hint
  simpa only [F, zero_pow two_ne_zero, add_zero, Real.one_rpow, one_mul] using h

end OMA.GegenbauerPreparation


namespace OMA.GegenbauerPreparation

lemma real_power_euler_first {b : ℝ} (hb : 0 < b) (ν : ℝ) :
    b * (ν*b^(ν-1))=ν*b^ν := by
  rw [Real.rpow_sub_one hb.ne']
  field_simp

lemma real_power_euler_second {b : ℝ} (hb : 0 < b) (ν : ℝ) :
    b^2*(ν*(ν-1)*b^(ν-2))=ν*(ν-1)*b^ν := by
  rw [Real.rpow_sub hb, Real.rpow_two]
  field_simp

lemma hyperbolic_power_pointwise_algebra (ℓ ν x r t : ℝ) (hr : r ≠ 0)
    (hs : r^2+x^2=1) (hb : 0 < -x-r*t) :
    r^2*(ν*(ν-1)*(-x-r*t)^(ν-2)) - 2*x*r*t*(ν*(ν-1)*(-x-r*t)^(ν-2)) +
      x^2*t^2*(ν*(ν-1)*(-x-r*t)^(ν-2)) - t/r*(-ν*(-x-r*t)^(ν-1)) -
      (2*ℓ+1)*x*(-ν*(-x-r*t)^(ν-1)) +
      (2*ℓ+1)*x^2*t/r*(-ν*(-x-r*t)^(ν-1)) +
      ν*(ν+2*ℓ)*(-x-r*t)^ν =
      (1+t^2)*(ν*(ν-1)*(-x-r*t)^(ν-2)) + 2*ℓ*t/r*(-ν*(-x-r*t)^(ν-1)) := by
  apply hyperbolic_homogeneity_gegenbauer_algebra ℓ ν x r t
    ((-x-r*t)^ν) (-ν*(-x-r*t)^(ν-1)) (-ν*(-x-r*t)^(ν-1))
    (ν*(ν-1)*(-x-r*t)^(ν-2)) (ν*(ν-1)*(-x-r*t)^(ν-2))
    (ν*(ν-1)*(-x-r*t)^(ν-2)) hr hs
  · nlinarith [real_power_euler_first hb ν]
  · nlinarith [real_power_euler_second hb ν]
  · ring

end OMA.GegenbauerPreparation


namespace OMA.GegenbauerPreparation

lemma laplaceNormalizingConstant_beta {ℓ : ℝ} (hl : 0 < ℓ) :
    laplaceNormalizingConstant ℓ = (2 : ℝ)^(1-2*ℓ) / ProbabilityTheory.beta ℓ ℓ := by
  have hg := Real.Gamma_mul_Gamma_add_half ℓ
  have h0 := (Real.Gamma_pos_of_pos hl).ne'
  have h1 := (Real.Gamma_pos_of_pos (show 0 < 2*ℓ by linarith)).ne'
  have hp := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold laplaceNormalizingConstant ProbabilityTheory.beta
  rw [show ℓ+ℓ=2*ℓ by ring]
  field_simp
  rw [show (ℓ*2+1)/2=ℓ+1/2 by ring, show ℓ*2=2*ℓ by ring]
  nlinarith [hg]

lemma laplace_affine_density {ℓ t : ℝ} (hl : 0 < ℓ)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal ℓ ℓ ((t+1)/2) / 2 =
      laplaceNormalizingConstant ℓ * (1-t^2)^(ℓ-1) := by
  have hu : 0 < (t+1)/2 ∧ (t+1)/2 < 1 := by constructor <;> linarith [ht.1,ht.2]
  have hw : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  have hp : ((t+1)/2)^(ℓ-1)*(1-(t+1)/2)^(ℓ-1) =
      (1-t^2)^(ℓ-1)/(4:ℝ)^(ℓ-1) := by
    rw [← Real.mul_rpow hu.1.le (by linarith [hu.2]),
      show (t+1)/2*(1-(t+1)/2)=(1-t^2)/4 by ring,
      Real.div_rpow hw (by norm_num)]
  have hc : (2:ℝ)*2^(1-2*ℓ)*4^(ℓ-1)=1 := by
    have h4 : (4:ℝ)^(ℓ-1)=(2:ℝ)^(2*(ℓ-1)) := by
      rw [Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4, mul_assoc, ← Real.rpow_add (by norm_num),
      show (1-2*ℓ)+2*(ℓ-1)=(-1:ℝ) by ring]
    norm_num
  have hb := (ProbabilityTheory.beta_pos hl hl).ne'
  have h4 := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<4) (ℓ-1)).ne'
  rw [ProbabilityTheory.betaPDFReal, if_pos hu, laplaceNormalizingConstant_beta hl]
  calc
    _ = (((t+1)/2)^(ℓ-1)*(1-(t+1)/2)^(ℓ-1))/(2*ProbabilityTheory.beta ℓ ℓ) := by ring
    _ = _ := by
      rw [hp]
      field_simp
      have hh := congrArg (fun q : ℝ => (1-t^2)^(ℓ-1)*q) hc
      rw [show 1-ℓ*2=1-2*ℓ by ring]
      nlinarith [hh]

end OMA.GegenbauerPreparation


open Set
namespace OMA.GegenbauerPreparation

lemma laplaceBase_norm_le_one {x t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : ‖laplaceBase x t‖ ≤ 1 := by
  have he : laplaceBase x t = (⟨x,Real.sqrt (1-x^2)*t⟩ : ℂ) := by
    apply Complex.ext <;> simp [laplaceBase]
  rw [he]
  exact laplace_base_norm_le_one hx ht

lemma laplaceBaseFirst_norm_bound {x t d : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hd : 0 < d) (hr : d ≤ Real.sqrt (1-x^2)) :
    ‖laplaceBaseFirst x t‖ ≤ 1+1/d := by
  have hx' : |x| ≤ 1 := abs_le.mpr hx
  have ht' : |t| ≤ 1 := abs_le.mpr ht
  have hs : 0 < Real.sqrt (1-x^2) := hd.trans_le hr
  have h := norm_add_le (1 : ℂ) (Complex.I * ((-x/Real.sqrt (1-x^2)*t : ℝ) : ℂ))
  simp only [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_nonneg hs.le] at h
  change ‖laplaceBaseFirst x t‖ ≤ _ at h
  calc
    _ ≤ 1+|x|/Real.sqrt (1-x^2)*|t| := h
    _ ≤ 1+1/d*1 := by gcongr
    _ = _ := by ring

lemma laplaceBaseSecond_norm_bound {x t d : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hd : 0 < d) (hr : d ≤ Real.sqrt (1-x^2)) :
    ‖laplaceBaseSecond x t‖ ≤ 1/d^3 := by
  have ht' : |t| ≤ 1 := abs_le.mpr ht
  have hs : 0 < Real.sqrt (1-x^2) := hd.trans_le hr
  simp only [laplaceBaseSecond, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_of_nonneg hs.le]
  gcongr

lemma laplacePower_first_norm_bound {x t d ν : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hd : 0 < d) (hr : d ≤ Real.sqrt (1-x^2)) (hn : 1 ≤ ν) :
    ‖powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t‖ ≤ ν*(1+1/d) := by
  rw [norm_mul]
  exact mul_le_mul (norm_powerFirst_le hn (laplaceBase_norm_le_one hx ht))
    (laplaceBaseFirst_norm_bound hx ht hd hr) (norm_nonneg _) (by linarith)

lemma laplacePower_second_norm_bound {x t d ν : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hd : 0 < d) (hr : d ≤ Real.sqrt (1-x^2)) (hn : 2 ≤ ν) :
    ‖powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t +
      powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t‖ ≤
      ν*(ν-1)*(1+1/d)^2+ν/d^3 := by
  have hn0 : 0 ≤ ν := by linarith
  have hn1 : 0 ≤ ν-1 := by linarith
  have hd0 : 0 ≤ 1+1/d := by positivity
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  have h1 := norm_powerFirst_le (by linarith : 1 ≤ ν) (laplaceBase_norm_le_one hx ht)
  have h2 := norm_powerSecond_le hn (laplaceBase_norm_le_one hx ht)
  have h3 := laplaceBaseFirst_norm_bound hx ht hd hr
  have h4 := laplaceBaseSecond_norm_bound ht hd hr
  calc
    _ ≤ (ν*(ν-1))*(1+1/d)*(1+1/d)+ν*(1/d^3) := by gcongr
    _ = _ := by ring

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

lemma measurable_complex_real_power (ν : ℝ) : Measurable (fun z : ℂ => z^(ν : ℂ)) := by
  simp only [Complex.cpow_def]
  apply Measurable.ite (by measurability) measurable_const
  exact Complex.measurable_exp.comp (Complex.measurable_log.mul_const _)

lemma measurable_powerFirst (ν : ℝ) : Measurable (powerFirst ν) := by
  have he : (ν : ℂ)-1=((ν-1 : ℝ) : ℂ) := by push_cast; rfl
  unfold powerFirst
  rw [he]
  exact measurable_const.mul (measurable_complex_real_power _)

lemma measurable_powerSecond (ν : ℝ) : Measurable (powerSecond ν) := by
  have he : (ν : ℂ)-2=((ν-2 : ℝ) : ℂ) := by push_cast; rfl
  unfold powerSecond
  rw [he]
  exact measurable_const.mul (measurable_complex_real_power _)

lemma gegenbauerLaplaceMeasure_ae_ne_zero (ℓ : ℝ) :
    ∀ᵐ t ∂gegenbauerLaplaceMeasure ℓ, t ≠ 0 := by
  haveI : NullSingletonClass (ProbabilityTheory.betaMeasure ℓ ℓ) := by
    unfold ProbabilityTheory.betaMeasure
    infer_instance
  unfold gegenbauerLaplaceMeasure
  apply (ae_map_iff (by fun_prop)
    (show MeasurableSet {t : ℝ | t ≠ 0} from isOpen_ne.measurableSet)).mpr
  filter_upwards [(ProbabilityTheory.betaMeasure ℓ ℓ).ae_ne (1/2)] with t ht
  intro hz
  apply ht
  linarith

lemma integrable_laplacePower_first {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) {x ν : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hn : 1 ≤ ν) :
    Integrable (fun t => (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re) μ := by
  have hm : Measurable (fun t => (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re) := by
    apply Complex.measurable_re.comp
    apply Measurable.mul
    · apply (measurable_powerFirst ν).comp
      unfold laplaceBase
      fun_prop
    · unfold laplaceBaseFirst
      fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable (ν*(1+1/Real.sqrt (1-x^2)))
  filter_upwards [hs] with t ht
  exact (Complex.abs_re_le_norm _).trans
    (laplacePower_first_norm_bound ⟨hx.1.le,hx.2.le⟩ ht
      (Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2])) le_rfl hn)

lemma integrable_laplacePower_second {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) {x ν : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hn : 2 ≤ ν) :
    Integrable (fun t => (powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t+
      powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t).re) μ := by
  have hb : Measurable (laplaceBase x) := by unfold laplaceBase; fun_prop
  have h1 : Measurable (laplaceBaseFirst x) := by unfold laplaceBaseFirst; fun_prop
  have h2 : Measurable (laplaceBaseSecond x) := by unfold laplaceBaseSecond; fun_prop
  have hm := Complex.measurable_re.comp (((((measurable_powerSecond ν).comp hb).mul h1).mul h1).add
    (((measurable_powerFirst ν).comp hb).mul h2))
  apply Integrable.of_bound hm.aestronglyMeasurable
    (ν*(ν-1)*(1+1/Real.sqrt (1-x^2))^2+ν/(Real.sqrt (1-x^2))^3)
  filter_upwards [hs] with t ht
  exact (Complex.abs_re_le_norm _).trans
    (laplacePower_second_norm_bound ⟨hx.1.le,hx.2.le⟩ ht
      (Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2])) le_rfl hn)

end OMA.GegenbauerPreparation


open Set MeasureTheory Filter Topology
namespace OMA.GegenbauerPreparation

lemma laplaceBase_mem_slitPlane_of_ne {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : t ≠ 0) :
    laplaceBase x t ∈ Complex.slitPlane := by
  right
  have hr : Real.sqrt (1-x^2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2])).ne'
  simpa only [laplaceBase, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] using
    mul_ne_zero hr ht

lemma hasDerivAt_laplacePower_x_of_ne {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (ht : t ≠ 0) (ν : ℝ) :
    HasDerivAt (fun u => (laplaceBase u t ^ (ν : ℂ)).re)
      (powerFirst ν (laplaceBase x t) * laplaceBaseFirst x t).re x := by
  exact hasDerivAt_complex_re (hasDerivAt_real_complex_power
    (hasDerivAt_laplaceBase hx t) ν (laplaceBase_mem_slitPlane_of_ne hx ht))

lemma hasDerivAt_integral_laplacePower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) (h0 : ∀ᵐ t ∂μ, t ≠ 0) {x ν : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hn : 1 ≤ ν) :
    HasDerivAt (fun y => ∫ t, (laplaceBase y t ^ (ν : ℂ)).re ∂μ)
      (∫ t, (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re ∂μ) x := by
  let b := (1+|x|)/2
  let d := Real.sqrt (1-b^2)
  have hax : |x| < 1 := abs_lt.mpr hx
  have hb : 0 < b ∧ b < 1 := by dsimp [b]; constructor <;> linarith [abs_nonneg x]
  have hxb : |x| < b := by dsimp [b]; linarith
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith [hb.1,hb.2])
  have hsN : Ioo (-b) b ∈ 𝓝 x := Ioo_mem_nhds (by linarith [(neg_abs_le x)])
    (lt_of_le_of_lt (le_abs_self x) hxb)
  have hbounds : ∀ y ∈ Ioo (-b) b, y ∈ Icc (-1 : ℝ) 1 ∧ d ≤ Real.sqrt (1-y^2) := by
    intro y hy
    constructor
    · constructor <;> linarith [hy.1,hy.2,hb.2]
    · apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg (sub_nonneg.mpr hy.2.le) (show 0 ≤ b+y by linarith [hy.1])]
  have hmeas : ∀ y : ℝ, Measurable (fun t => (laplaceBase y t ^ (ν : ℂ)).re) := by
    intro y
    apply Complex.measurable_re.comp
    apply (measurable_complex_real_power ν).comp
    unfold laplaceBase
    fun_prop
  have hmeas' : Measurable (fun t => (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re) := by
    apply Complex.measurable_re.comp
    apply Measurable.mul
    · apply (measurable_powerFirst ν).comp
      unfold laplaceBase
      fun_prop
    · unfold laplaceBaseFirst
      fun_prop
  have hint : Integrable (fun t => (laplaceBase x t ^ (ν : ℂ)).re) μ := by
    apply Integrable.of_bound (hmeas x).aestronglyMeasurable 1
    filter_upwards [hs] with t ht
    apply (Complex.abs_re_le_norm _).trans
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_one (norm_nonneg _) (laplaceBase_norm_le_one ⟨hx.1.le,hx.2.le⟩ ht) (by linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y t => (laplaceBase y t ^ (ν : ℂ)).re)
    (F' := fun y t => (powerFirst ν (laplaceBase y t)*laplaceBaseFirst y t).re)
    (bound := fun _ => ν*(1+1/d)) hsN (Eventually.of_forall fun y => (hmeas y).aestronglyMeasurable)
    hint hmeas'.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [hs] with t ht
    intro y hy
    exact (Complex.abs_re_le_norm _).trans (laplacePower_first_norm_bound
      (hbounds y hy).1 ht hd (hbounds y hy).2 hn)
  · filter_upwards [h0] with t ht
    intro y hy
    apply hasDerivAt_laplacePower_x_of_ne _ ht ν
    constructor <;> linarith [hy.1,hy.2,hb.2]

lemma circle_uniform_neighborhood {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∃ (s : Set ℝ) (d : ℝ), s ∈ 𝓝 x ∧ 0 < d ∧
      ∀ y ∈ s, y ∈ Ioo (-1 : ℝ) 1 ∧ d ≤ Real.sqrt (1-y^2) := by
  let b := (1+|x|)/2
  have hax : |x| < 1 := abs_lt.mpr hx
  have hb : 0 < b ∧ b < 1 := by dsimp [b]; constructor <;> linarith [abs_nonneg x]
  have hxb : |x| < b := by dsimp [b]; linarith
  refine ⟨Ioo (-b) b, Real.sqrt (1-b^2), Ioo_mem_nhds ?_ ?_, ?_, ?_⟩
  · linarith [neg_abs_le x]
  · exact lt_of_le_of_lt (le_abs_self x) hxb
  · exact Real.sqrt_pos.mpr (by nlinarith [hb.1,hb.2])
  · intro y hy
    constructor
    · constructor <;> linarith [hy.1,hy.2,hb.2]
    · apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg (sub_nonneg.mpr hy.2.le) (show 0 ≤ b+y by linarith [hy.1])]

lemma hasDerivAt_laplacePower_xx_of_ne {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (ht : t ≠ 0) (ν : ℝ) :
    HasDerivAt (fun u => (powerFirst ν (laplaceBase u t) * laplaceBaseFirst u t).re)
      (powerSecond ν (laplaceBase x t) * laplaceBaseFirst x t * laplaceBaseFirst x t +
        powerFirst ν (laplaceBase x t) * laplaceBaseSecond x t).re x := by
  exact hasDerivAt_complex_re ((hasDerivAt_real_powerFirst
    (hasDerivAt_laplaceBase hx t) ν (laplaceBase_mem_slitPlane_of_ne hx ht)).mul
    (hasDerivAt_laplaceBaseFirst hx t))

lemma hasDerivAt_integral_laplacePower_first {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) (h0 : ∀ᵐ t ∂μ, t ≠ 0) {x ν : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hn : 2 ≤ ν) :
    HasDerivAt (fun y => ∫ t, (powerFirst ν (laplaceBase y t)*laplaceBaseFirst y t).re ∂μ)
      (∫ t, (powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t+
        powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t).re ∂μ) x := by
  obtain ⟨s,d,hsN,hd,hbounds⟩ := circle_uniform_neighborhood hx
  have hb : ∀ y : ℝ, Measurable (laplaceBase y) := by intro y; unfold laplaceBase; fun_prop
  have h1 : ∀ y : ℝ, Measurable (laplaceBaseFirst y) := by intro y; unfold laplaceBaseFirst; fun_prop
  have h2 : ∀ y : ℝ, Measurable (laplaceBaseSecond y) := by intro y; unfold laplaceBaseSecond; fun_prop
  have hm : ∀ y : ℝ, Measurable (fun t => (powerFirst ν (laplaceBase y t)*laplaceBaseFirst y t).re) :=
    fun y => Complex.measurable_re.comp (((measurable_powerFirst ν).comp (hb y)).mul (h1 y))
  have hm' := Complex.measurable_re.comp
    (((((measurable_powerSecond ν).comp (hb x)).mul (h1 x)).mul (h1 x)).add
      (((measurable_powerFirst ν).comp (hb x)).mul (h2 x)))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => (powerFirst ν (laplaceBase y t)*laplaceBaseFirst y t).re)
    (F' := fun y t => (powerSecond ν (laplaceBase y t)*laplaceBaseFirst y t*laplaceBaseFirst y t+
      powerFirst ν (laplaceBase y t)*laplaceBaseSecond y t).re)
    (bound := fun _ => ν*(ν-1)*(1+1/d)^2+ν/d^3)
    hsN (Eventually.of_forall fun y => (hm y).aestronglyMeasurable)
    (integrable_laplacePower_first hs hx (by linarith)) hm'.aestronglyMeasurable
    ?_ (integrable_const _) ?_).2
  · filter_upwards [hs] with t ht
    intro y hy
    have hy' := (hbounds y hy).1
    exact (Complex.abs_re_le_norm _).trans (laplacePower_second_norm_bound
      ⟨hy'.1.le,hy'.2.le⟩ ht hd (hbounds y hy).2 hn)
  · filter_upwards [h0] with t ht
    intro y hy
    exact hasDerivAt_laplacePower_xx_of_ne (hbounds y hy).1 ht ν

end OMA.GegenbauerPreparation


open Set MeasureTheory ProbabilityTheory Filter
namespace OMA.GegenbauerPreparation

lemma betaPDFReal_nonneg {ℓ : ℝ} (hl : 0 < ℓ) (u : ℝ) : 0 ≤ betaPDFReal ℓ ℓ u := by
  by_cases hu : 0 < u ∧ u < 1
  · exact (betaPDFReal_pos hu.1 hu.2 hl hl).le
  · simp only [betaPDFReal, if_neg hu, le_refl]

lemma integral_betaMeasure_eq_interval {ℓ : ℝ} (hl : 0 < ℓ) (F : ℝ → ℝ) :
    (∫ u, F u ∂betaMeasure ℓ ℓ) = ∫ u in (0 : ℝ)..1, betaPDFReal ℓ ℓ u*F u := by
  have hm : Measurable (betaPDF ℓ ℓ) := ENNReal.measurable_ofReal.comp (measurable_betaPDFReal ℓ ℓ)
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg hl _), smul_eq_mul]
  have he : (fun u => betaPDFReal ℓ ℓ u*F u) =
      (Ioo (0 : ℝ) 1).indicator (fun u => betaPDFReal ℓ ℓ u*F u) := by
    funext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp only [indicator_of_mem hu]
    · have hu' : ¬(0 < u ∧ u < 1) := hu
      simp only [indicator_of_notMem hu, betaPDFReal, if_neg hu', zero_mul]
  calc
    _ = ∫ u, (Ioo (0 : ℝ) 1).indicator (fun u => betaPDFReal ℓ ℓ u*F u) u :=
      congrArg (fun f : ℝ → ℝ => ∫ u, f u) he
    _ = ∫ u in Ioo (0 : ℝ) 1, betaPDFReal ℓ ℓ u*F u := integral_indicator measurableSet_Ioo
    _ = _ := by rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

lemma integral_gegenbauerLaplaceMeasure_eq_weight {ℓ : ℝ} (hl : 0 < ℓ)
    {F : ℝ → ℝ} (hF : Measurable F) :
    (∫ t, F t ∂gegenbauerLaplaceMeasure ℓ) =
      ∫ t in (-1 : ℝ)..1, laplaceNormalizingConstant ℓ*(1-t^2)^(ℓ-1)*F t := by
  unfold gegenbauerLaplaceMeasure
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable, integral_betaMeasure_eq_interval hl]
  let q := fun t : ℝ => laplaceNormalizingConstant ℓ*(1-t^2)^(ℓ-1)*F t
  have he : (∫ u in (0 : ℝ)..1, betaPDFReal ℓ ℓ u * F (2*u-1)) =
      ∫ u in (0 : ℝ)..1, 2*q (-1+2*u) := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [uIoo_of_le (by norm_num)] at hu
    have ht : -1+2*u ∈ Ioo (-1 : ℝ) 1 := by constructor <;> linarith [hu.1,hu.2]
    have hd := laplace_affine_density hl ht
    rw [show ((-1+2*u)+1)/2=u by ring] at hd
    change betaPDFReal ℓ ℓ u * F (2*u-1) = 2*q (-1+2*u)
    dsimp only [q]
    rw [show 2*u-1 = -1+2*u by ring]
    linear_combination 2*F (-1+2*u)*hd
  rw [he, intervalIntegral.integral_const_mul]
  have hc := intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := 1) q
    (by norm_num : (2 : ℝ) ≠ 0) (-1)
  norm_num only [mul_zero, add_zero, mul_one, neg_add_cancel_comm, invOf_eq_inv,
    smul_eq_mul] at hc
  rw [hc]
  dsimp only [q]
  ring

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

lemma laplacePower_even {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ν : ℝ) :
    Function.Even (fun t => (laplaceBase x t ^ (ν : ℂ)).re) := by
  intro t
  by_cases ht : t = 0
  · simp [ht]
  have him : (laplaceBase x t).im ≠ 0 := by
    have hr : Real.sqrt (1-x^2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2])).ne'
    simpa [laplaceBase] using mul_ne_zero hr ht
  have ha := (Complex.arg_lt_pi_iff.mpr (Or.inr him)).ne
  have he : laplaceBase x (-t) = (starRingEnd ℂ) (laplaceBase x t) := by
    apply Complex.ext <;> simp [laplaceBase]
  change (laplaceBase x (-t) ^ (ν : ℂ)).re = (laplaceBase x t ^ (ν : ℂ)).re
  rw [he]
  have h := congrArg Complex.re (Complex.conj_cpow (laplaceBase x t) (ν : ℂ) ha)
  simpa using h

lemma integral_symmetric_even {q : ℝ → ℝ} (he : Function.Even q)
    (hi : IntervalIntegrable q volume 0 1) :
    (∫ t in (-1 : ℝ)..1, q t)=2*(∫ t in (0 : ℝ)..1, q t) := by
  have hfun : (fun t => q (-t)) = q := funext he
  have hn : IntervalIntegrable q volume (-1) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (a := (0 : ℝ)) (b := 1)).mp hi
    rw [hfun] at h
    simpa only [neg_zero] using h.symm
  have hchange := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) q
  rw [hfun] at hchange
  simp only [neg_zero] at hchange
  have h := intervalIntegral.integral_add_adjacent_intervals hn hi
  rw [← hchange] at h
  linarith

lemma continuousOn_laplacePower_half {x ν : ℝ} (hn : 0 ≤ ν) :
    ContinuousOn (fun t => (laplaceBase x t ^ (ν : ℂ)).re) (Icc (0 : ℝ) 1) := by
  apply Complex.continuous_re.comp_continuousOn
  apply (continuousOn_cpow_closed_upper_nonneg hn).comp
  · unfold laplaceBase
    fun_prop
  · intro t ht
    simpa [laplaceBase] using mul_nonneg (Real.sqrt_nonneg (1-x^2)) ht.1

lemma laplaceAverage_eq_half_weight {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 0 ≤ ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x =
      2*laplaceNormalizingConstant ℓ *
        ∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*(laplaceBase x t ^ (ν : ℂ)).re := by
  have hb : (fun t => (⟨x, Real.sqrt (1-x^2)*t⟩ : ℂ)) = laplaceBase x := by
    funext t
    apply Complex.ext <;> simp [laplaceBase]
  unfold laplaceAverage
  simp_rw [congrFun hb]
  rw [integral_gegenbauerLaplaceMeasure_eq_weight hl]
  · let q := fun t => (1-t^2)^(ℓ-1)*(laplaceBase x t ^ (ν : ℂ)).re
    have hq : Function.Even q := by
      intro t
      dsimp only [q]
      rw [neg_sq]
      congr 1
      exact laplacePower_even hx ν t
    have hi : IntervalIntegrable q volume 0 1 := by
      apply (gegenbauer_weight_intervalIntegrable hl).mul_continuousOn
      rw [uIcc_of_le (by norm_num)]
      exact continuousOn_laplacePower_half hn
    have heq : (fun t => laplaceNormalizingConstant ℓ*(1-t^2)^(ℓ-1)*
        (laplaceBase x t ^ (ν : ℂ)).re) = fun t => laplaceNormalizingConstant ℓ*q t := by
      funext t
      dsimp only [q]
      ring
    rw [heq, intervalIntegral.integral_const_mul, integral_symmetric_even hq hi]
    ring
  · apply Complex.measurable_re.comp
    apply (measurable_complex_real_power ν).comp
    unfold laplaceBase
    fun_prop

end OMA.GegenbauerPreparation


open Set Filter Topology MeasureTheory
namespace OMA.GegenbauerPreparation

lemma laplacePower_first_even {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ν : ℝ) :
    Function.Even (fun t => (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re) := by
  intro t
  by_cases ht : t = 0
  · simp [ht]
  have he : (fun y => (laplaceBase y (-t) ^ (ν : ℂ)).re) =ᶠ[𝓝 x]
      (fun y => (laplaceBase y t ^ (ν : ℂ)).re) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact laplacePower_even hy ν t
  have h := he.deriv_eq
  rw [(hasDerivAt_laplacePower_x_of_ne hx (neg_ne_zero.mpr ht) ν).deriv,
    (hasDerivAt_laplacePower_x_of_ne hx ht ν).deriv] at h
  exact h

lemma laplacePower_second_even {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ν : ℝ) :
    Function.Even (fun t => (powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t+
      powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t).re) := by
  intro t
  by_cases ht : t = 0
  · simp [ht]
  have he : (fun y => (powerFirst ν (laplaceBase y (-t))*laplaceBaseFirst y (-t)).re) =ᶠ[𝓝 x]
      (fun y => (powerFirst ν (laplaceBase y t)*laplaceBaseFirst y t).re) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact laplacePower_first_even hy ν t
  have h := he.deriv_eq
  rw [(hasDerivAt_laplacePower_xx_of_ne hx (neg_ne_zero.mpr ht) ν).deriv,
    (hasDerivAt_laplacePower_xx_of_ne hx ht ν).deriv] at h
  exact h

lemma integral_gegenbauerLaplaceMeasure_eq_half {ℓ : ℝ} (hl : 0 < ℓ)
    {F : ℝ → ℝ} (hF : Measurable F) (he : Function.Even F)
    (hc : ContinuousOn F (Icc (0 : ℝ) 1)) :
    (∫ t, F t ∂gegenbauerLaplaceMeasure ℓ) = 2*laplaceNormalizingConstant ℓ *
      ∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*F t := by
  rw [integral_gegenbauerLaplaceMeasure_eq_weight hl hF]
  let q := fun t => (1-t^2)^(ℓ-1)*F t
  have hq : Function.Even q := by
    intro t
    dsimp only [q]
    rw [neg_sq]
    congr 1
    exact he t
  have hi : IntervalIntegrable q volume 0 1 := by
    apply (gegenbauer_weight_intervalIntegrable hl).mul_continuousOn
    rw [uIcc_of_le (by norm_num)]
    exact hc
  have heq : (fun t => laplaceNormalizingConstant ℓ*(1-t^2)^(ℓ-1)*F t) =
      fun t => laplaceNormalizingConstant ℓ*q t := by
    funext t
    dsimp only [q]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_symmetric_even hq hi]
  ring

lemma continuousOn_laplacePower_first_half {ν : ℝ} (hn : 1 ≤ ν) (x : ℝ) :
    ContinuousOn (fun t => (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re)
      (Icc (0 : ℝ) 1) := by
  have hb : ContinuousOn (laplaceBase x) (Icc (0 : ℝ) 1) := by unfold laplaceBase; fun_prop
  have hm : MapsTo (laplaceBase x) (Icc (0 : ℝ) 1) {z : ℂ | 0 ≤ z.im} := by
    intro t ht
    simpa [laplaceBase] using mul_nonneg (Real.sqrt_nonneg (1-x^2)) ht.1
  exact Complex.continuous_re.comp_continuousOn
    (((continuousOn_powerFirst_closed_upper hn).comp hb hm).mul (by unfold laplaceBaseFirst; fun_prop))

lemma continuousOn_laplacePower_second_half {ν : ℝ} (hn : 2 ≤ ν) (x : ℝ) :
    ContinuousOn (fun t => (powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t+
      powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t).re) (Icc (0 : ℝ) 1) := by
  have hb : ContinuousOn (laplaceBase x) (Icc (0 : ℝ) 1) := by unfold laplaceBase; fun_prop
  have hm : MapsTo (laplaceBase x) (Icc (0 : ℝ) 1) {z : ℂ | 0 ≤ z.im} := by
    intro t ht
    simpa [laplaceBase] using mul_nonneg (Real.sqrt_nonneg (1-x^2)) ht.1
  have h1 : ContinuousOn (laplaceBaseFirst x) (Icc (0 : ℝ) 1) := by unfold laplaceBaseFirst; fun_prop
  have h2 : ContinuousOn (laplaceBaseSecond x) (Icc (0 : ℝ) 1) := by unfold laplaceBaseSecond; fun_prop
  exact Complex.continuous_re.comp_continuousOn
    (((((continuousOn_powerSecond_closed_upper hn).comp hb hm).mul h1).mul h1).add
      (((continuousOn_powerFirst_closed_upper (by linarith : 1 ≤ ν)).comp hb hm).mul h2))

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

lemma laplace_weighted_integral_ode {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 ≤ ν)
    (hx : x ∈ Ioo (-1 : ℝ) 0) :
    (1-x^2) * (∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*
      (powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t+
        powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t).re) -
      (2*ℓ+1)*x*(∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*
        (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re) +
      ν*(ν+2*ℓ)*(∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*(laplaceBase x t ^ (ν : ℂ)).re) =
      ν*Real.sin (Real.pi*ν)*(-x)^(ν-1)/Real.sqrt (1-x^2) := by
  let r := Real.sqrt (1-x^2)
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hp : 0 < 1-x^2 := by nlinarith [hx'.1,hx'.2]
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r^2=1-x^2 := Real.sq_sqrt hp.le
  let f := fun t => (laplaceBase x t ^ (ν : ℂ)).re
  let fx := fun t => (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re
  let fxx := fun t => (powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t+
        powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t).re
  have he : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1-t^2)*(laplaceNormalDerivative ν x r t/r^2)-2*ℓ*t*(laplaceNormal ν x r t/r^2) =
        -r^2*fxx t+(2*ℓ+1)*x*fx t-ν*(ν+2*ℓ)*f t := by
    intro t ht
    have hz := laplaceBase_mem_slitPlane hx' ht.1
    have ho : r^2*fxx t-(2*ℓ+1)*x*fx t+ν*(ν+2*ℓ)*f t =
        (1-t^2)*(powerSecond ν (laplaceBase x t)).re-
          2*ℓ*t/r*(powerFirst ν (laplaceBase x t)).im := by
      dsimp only [fxx,fx,f]
      rw [hr2]
      exact laplace_power_pointwise_ode hx' ℓ ν t (Complex.slitPlane_ne_zero hz)
    have hb : (x : ℂ)+Complex.I*((r*t : ℝ) : ℂ)=laplaceBase x t := rfl
    convert! (congrArg (fun q : ℝ => -q) ho).symm using 1
    · simp only [laplaceNormalDerivative,laplaceNormal,hb,Complex.mul_re,
        Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub]
      field_simp [hr.ne']
      ring
    · ring
  have h := weighted_gegenbauer_operator_integral (r := r) (A := (2*ℓ+1)*x)
    (k := ν*(ν+2*ℓ)) hl (continuousOn_laplacePower_half (by linarith : 0 ≤ ν))
    (continuousOn_laplacePower_first_half (by linarith : 1 ≤ ν) x)
    (continuousOn_laplacePower_second_half hn x)
    ((continuousOn_laplaceNormal (by linarith : 1 ≤ ν) hr.le x).div_const (r^2))
    ((continuousOn_laplaceNormalDerivative hn hr.le x).div_const (r^2))
    (fun t ht => (hasDerivAt_laplaceNormal hr ht.1 x).div_const (r^2)) he
  simp only [laplaceNormal,mul_zero,Complex.ofReal_zero,mul_zero,add_zero] at h
  rw [powerFirst_normal_at_negative hx.2 ν,hr2] at h
  convert! h using 1
  dsimp only [r]
  field_simp [(Real.sqrt_pos.mpr hp).ne']
  rw [Real.sq_sqrt hp.le]

lemma laplace_weighted_integral_operator_boundary {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 ≤ ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1-x^2) * (∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*
      (powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t+
        powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t).re) -
      (2*ℓ+1)*x*(∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*
        (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re) +
      ν*(ν+2*ℓ)*(∫ t in (0 : ℝ)..1, (1-t^2)^(ℓ-1)*(laplaceBase x t ^ (ν : ℂ)).re) =
      (powerFirst ν (x : ℂ)*Complex.I).re/Real.sqrt (1-x^2) := by
  let r := Real.sqrt (1-x^2)
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := hx
  have hp : 0 < 1-x^2 := by nlinarith [hx'.1,hx'.2]
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r^2=1-x^2 := Real.sq_sqrt hp.le
  let f := fun t => (laplaceBase x t ^ (ν : ℂ)).re
  let fx := fun t => (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re
  let fxx := fun t => (powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t+
        powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t).re
  have he : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1-t^2)*(laplaceNormalDerivative ν x r t/r^2)-2*ℓ*t*(laplaceNormal ν x r t/r^2) =
        -r^2*fxx t+(2*ℓ+1)*x*fx t-ν*(ν+2*ℓ)*f t := by
    intro t ht
    have hz := laplaceBase_mem_slitPlane hx' ht.1
    have ho : r^2*fxx t-(2*ℓ+1)*x*fx t+ν*(ν+2*ℓ)*f t =
        (1-t^2)*(powerSecond ν (laplaceBase x t)).re-
          2*ℓ*t/r*(powerFirst ν (laplaceBase x t)).im := by
      dsimp only [fxx,fx,f]
      rw [hr2]
      exact laplace_power_pointwise_ode hx' ℓ ν t (Complex.slitPlane_ne_zero hz)
    have hb : (x : ℂ)+Complex.I*((r*t : ℝ) : ℂ)=laplaceBase x t := rfl
    convert! (congrArg (fun q : ℝ => -q) ho).symm using 1
    · simp only [laplaceNormalDerivative,laplaceNormal,hb,Complex.mul_re,
        Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub]
      field_simp [hr.ne']
      ring
    · ring
  have h := weighted_gegenbauer_operator_integral (r := r) (A := (2*ℓ+1)*x)
    (k := ν*(ν+2*ℓ)) hl (continuousOn_laplacePower_half (by linarith : 0 ≤ ν))
    (continuousOn_laplacePower_first_half (by linarith : 1 ≤ ν) x)
    (continuousOn_laplacePower_second_half hn x)
    ((continuousOn_laplaceNormal (by linarith : 1 ≤ ν) hr.le x).div_const (r^2))
    ((continuousOn_laplaceNormalDerivative hn hr.le x).div_const (r^2))
    (fun t ht => (hasDerivAt_laplaceNormal hr ht.1 x).div_const (r^2)) he
  simp only [laplaceNormal,mul_zero,Complex.ofReal_zero,mul_zero,add_zero] at h
  rw [hr2] at h
  convert! h using 1
  dsimp only [r]
  field_simp [(Real.sqrt_pos.mpr hp).ne']
  rw [Real.sq_sqrt hp.le]

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

noncomputable def laplaceAverageVelocity (μ : Measure ℝ) (ν x : ℝ) : ℝ :=
  ∫ t, (powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re ∂μ
noncomputable def laplaceAverageAcceleration (μ : Measure ℝ) (ν x : ℝ) : ℝ :=
  ∫ t, (powerSecond ν (laplaceBase x t)*laplaceBaseFirst x t*laplaceBaseFirst x t+
    powerFirst ν (laplaceBase x t)*laplaceBaseSecond x t).re ∂μ

lemma laplaceAverage_eq_base_integral (μ : Measure ℝ) (ν x : ℝ) :
    laplaceAverage μ ν x = ∫ t, (laplaceBase x t ^ (ν : ℂ)).re ∂μ := by
  apply integral_congr_ae
  filter_upwards [] with t
  have he : (⟨x, Real.sqrt (1-x^2)*t⟩ : ℂ)=laplaceBase x t := by
    apply Complex.ext <;> simp [laplaceBase]
  rw [he]

lemma hasDerivAt_laplaceAverage {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 1 ≤ ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν)
      (laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν x) x := by
  haveI := gegenbauerLaplaceMeasure_probability hl
  have he : laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν =
      fun y => ∫ t, (laplaceBase y t ^ (ν : ℂ)).re ∂gegenbauerLaplaceMeasure ℓ := by
    funext y
    exact laplaceAverage_eq_base_integral _ _ _
  rw [he]
  exact hasDerivAt_integral_laplacePower (gegenbauerLaplaceMeasure_support ℓ)
    (gegenbauerLaplaceMeasure_ae_ne_zero ℓ) hx hn

lemma hasDerivAt_laplaceAverageVelocity {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 ≤ ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν)
      (laplaceAverageAcceleration (gegenbauerLaplaceMeasure ℓ) ν x) x := by
  haveI := gegenbauerLaplaceMeasure_probability hl
  exact hasDerivAt_integral_laplacePower_first (gegenbauerLaplaceMeasure_support ℓ)
    (gegenbauerLaplaceMeasure_ae_ne_zero ℓ) hx hn

lemma laplaceAverage_inhomogeneous_ode {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 ≤ ν)
    (hx : x ∈ Ioo (-1 : ℝ) 0) :
    (1-x^2)*laplaceAverageAcceleration (gegenbauerLaplaceMeasure ℓ) ν x-
      (2*ℓ+1)*x*laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν x+
      ν*(ν+2*ℓ)*laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x =
      2*laplaceNormalizingConstant ℓ*ν*Real.sin (Real.pi*ν)*(-x)^(ν-1)/Real.sqrt (1-x^2) := by
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have hb : Measurable (laplaceBase x) := by unfold laplaceBase; fun_prop
  have h1 : Measurable (laplaceBaseFirst x) := by unfold laplaceBaseFirst; fun_prop
  have h2 : Measurable (laplaceBaseSecond x) := by unfold laplaceBaseSecond; fun_prop
  have hm1 := Complex.measurable_re.comp (((measurable_powerFirst ν).comp hb).mul h1)
  have hm2 := Complex.measurable_re.comp
    (((((measurable_powerSecond ν).comp hb).mul h1).mul h1).add
      (((measurable_powerFirst ν).comp hb).mul h2))
  have j1 := integral_gegenbauerLaplaceMeasure_eq_half hl hm1
    (laplacePower_first_even hx' ν) (continuousOn_laplacePower_first_half (by linarith) x)
  have j2 := integral_gegenbauerLaplaceMeasure_eq_half hl hm2
    (laplacePower_second_even hx' ν) (continuousOn_laplacePower_second_half hn x)
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply] at j1 j2
  unfold laplaceAverageAcceleration laplaceAverageVelocity
  rw [j2,j1,laplaceAverage_eq_half_weight hl (by linarith) hx']
  have h := laplace_weighted_integral_ode hl hn hx
  linear_combination 2*laplaceNormalizingConstant ℓ*h

lemma laplaceAverage_operator_boundary {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 ≤ ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1-x^2)*laplaceAverageAcceleration (gegenbauerLaplaceMeasure ℓ) ν x-
      (2*ℓ+1)*x*laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν x+
      ν*(ν+2*ℓ)*laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x =
      2*laplaceNormalizingConstant ℓ*(powerFirst ν (x : ℂ)*Complex.I).re/Real.sqrt (1-x^2) := by
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := hx
  have hb : Measurable (laplaceBase x) := by unfold laplaceBase; fun_prop
  have h1 : Measurable (laplaceBaseFirst x) := by unfold laplaceBaseFirst; fun_prop
  have h2 : Measurable (laplaceBaseSecond x) := by unfold laplaceBaseSecond; fun_prop
  have hm1 := Complex.measurable_re.comp (((measurable_powerFirst ν).comp hb).mul h1)
  have hm2 := Complex.measurable_re.comp
    (((((measurable_powerSecond ν).comp hb).mul h1).mul h1).add
      (((measurable_powerFirst ν).comp hb).mul h2))
  have j1 := integral_gegenbauerLaplaceMeasure_eq_half hl hm1
    (laplacePower_first_even hx' ν) (continuousOn_laplacePower_first_half (by linarith) x)
  have j2 := integral_gegenbauerLaplaceMeasure_eq_half hl hm2
    (laplacePower_second_even hx' ν) (continuousOn_laplacePower_second_half hn x)
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply] at j1 j2
  unfold laplaceAverageAcceleration laplaceAverageVelocity
  rw [j2,j1,laplaceAverage_eq_half_weight hl (by linarith) hx']
  have h := laplace_weighted_integral_operator_boundary hl hn hx
  linear_combination 2*laplaceNormalizingConstant ℓ*h

lemma laplaceAverage_homogeneous_ode {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 ≤ ν)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1-x^2)*laplaceAverageAcceleration (gegenbauerLaplaceMeasure ℓ) ν x-
      (2*ℓ+1)*x*laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν x+
      ν*(ν+2*ℓ)*laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x = 0 := by
  rw [laplaceAverage_operator_boundary hl hn ⟨by linarith [hx.1],hx.2⟩,
    powerFirst_normal_at_nonneg hx.1.le ν]
  ring


end OMA.GegenbauerPreparation


namespace OMA.GegenbauerPreparation

lemma gegenbauer_degree_two {ℓ : ℝ} (hl : 0 ≤ ℓ) (x : ℝ) :
    OMA.S_mo_496065.gegenbauer ℓ 2 x = (2*(ℓ+1)*x^2-1)/(2*ℓ+1) := by
  unfold OMA.S_mo_496065.gegenbauer
  unfold ordinaryHypergeometric
  rw [ordinaryHypergeometric_sum_eq]
  have hz : ∀ n ∉ Finset.range 3,
      (ordinaryHypergeometricCoefficient (-2 : ℝ) (2*ℓ+2) (ℓ+1/2) n)*((1-x)/2)^n=0 := by
    intro n hn
    have hn3 : 3 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
    have hp : (ascPochhammer ℝ n).eval (-2 : ℝ)=0 :=
      (ascPochhammer_eval_eq_zero_iff n (-2 : ℝ)).mpr ⟨2,by omega,by norm_num⟩
    simp only [ordinaryHypergeometricCoefficient,hp,mul_zero,zero_mul]
  change (∑' n : ℕ, ordinaryHypergeometricCoefficient (-2 : ℝ) (2*ℓ+2) (ℓ+1/2) n * ((1-x)/2)^n)=_
  rw [tsum_eq_sum hz]
  norm_num [Finset.sum_range_succ,ordinaryHypergeometricCoefficient,ascPochhammer_succ_right,
    Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_natCast]
  have hc : ℓ+(1:ℝ)/2 ≠ 0 := by linarith
  have hc1 : ℓ+(1:ℝ)/2+1 ≠ 0 := by linarith
  have hd : 2*ℓ+1 ≠ 0 := by linarith
  field_simp
  ring

lemma gegenbauer_degree_two_le_one {ℓ x : ℝ} (hl : 0 ≤ ℓ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : OMA.S_mo_496065.gegenbauer ℓ 2 x ≤ 1 := by
  rw [gegenbauer_degree_two hl, div_le_one (by linarith : 0 < 2*ℓ+1)]
  have hx2 : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  nlinarith [mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 2*(ℓ+1) by linarith)]

end OMA.GegenbauerPreparation


open Set Filter Topology
namespace OMA.GegenbauerPreparation

noncomputable def positivePower (ν x : ℝ) : ℝ := (max x 0)^ν

lemma continuous_positivePower {ν : ℝ} (hn : 0 ≤ ν) : Continuous (positivePower ν) :=
  (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hn)

lemma hasDerivAt_positivePower {ν x : ℝ} (hn : 1 < ν) :
    HasDerivAt (positivePower ν) (ν*positivePower (ν-1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he : positivePower ν =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      simp only [positivePower,max_eq_right (show y ≤ 0 from le_of_lt hy),Real.zero_rpow (by linarith : ν ≠ 0)]
    have hd : ν*positivePower (ν-1) x=0 := by
      simp only [positivePower,max_eq_right hx.le,Real.zero_rpow (by linarith : ν-1 ≠ 0),mul_zero]
    rw [hd]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
  · have hz : positivePower ν 0=0 := by simp [positivePower,Real.zero_rpow (by linarith : ν ≠ 0)]
    have hr : HasDerivAt (fun y : ℝ => y^ν) 0 0 := by
      simpa only [Real.zero_rpow (by linarith : ν-1 ≠ 0),mul_zero] using
        (Real.hasDerivAt_rpow_const (x := 0) (p := ν) (Or.inr hn.le))
    have hl : HasDerivWithinAt (positivePower ν) 0 (Iic (0 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy => by simp only [positivePower,max_eq_right (show y ≤ 0 from hy),Real.zero_rpow (by linarith : ν ≠ 0)]) hz
    have hright : HasDerivWithinAt (positivePower ν) 0 (Ici (0 : ℝ)) 0 :=
      hr.hasDerivWithinAt.congr
        (fun y hy => by simp only [positivePower,max_eq_left (show 0 ≤ y from hy)])
        (by simp only [positivePower,max_self])
    have h := hl.union hright
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at h
    simpa only [positivePower,max_self,Real.zero_rpow (by linarith : ν-1 ≠ 0),mul_zero] using h
  · have he : positivePower ν =ᶠ[𝓝 x] (fun y => y^ν) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      simp only [positivePower,max_eq_left (show 0 ≤ y from le_of_lt hy)]
    simpa only [positivePower,max_eq_left hx.le] using
      (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hx.ne')).congr_of_eventuallyEq he

lemma hasDerivAt_positivePower_first {ν x : ℝ} (hn : 2 < ν) :
    HasDerivAt (fun y => ν*positivePower (ν-1) y)
      (ν*(ν-1)*positivePower (ν-2) x) x := by
  have h := (hasDerivAt_positivePower (x := x) (by linarith : 1 < ν-1)).const_mul ν
  convert! h using 1
  rw [show ν-1-1=ν-2 by ring]
  ring

lemma positivePower_euler_first {ν : ℝ} (hn : 1 < ν) (b : ℝ) :
    b*(ν*positivePower (ν-1) b)=ν*positivePower ν b := by
  by_cases hb : 0 < b
  · simpa only [positivePower,max_eq_left hb.le] using real_power_euler_first hb ν
  · have hb' : b ≤ 0 := le_of_not_gt hb
    simp only [positivePower,max_eq_right hb',Real.zero_rpow (by linarith : ν-1 ≠ 0),
      Real.zero_rpow (by linarith : ν ≠ 0),mul_zero]

lemma positivePower_euler_second {ν : ℝ} (hn : 2 < ν) (b : ℝ) :
    b^2*(ν*(ν-1)*positivePower (ν-2) b)=ν*(ν-1)*positivePower ν b := by
  by_cases hb : 0 < b
  · simpa only [positivePower,max_eq_left hb.le] using real_power_euler_second hb ν
  · have hb' : b ≤ 0 := le_of_not_gt hb
    simp only [positivePower,max_eq_right hb',Real.zero_rpow (by linarith : ν-2 ≠ 0),
      Real.zero_rpow (by linarith : ν ≠ 0),mul_zero]

end OMA.GegenbauerPreparation


open Set
namespace OMA.GegenbauerPreparation

lemma exact_main_of_corrected_laplace_higher
    (hrep : ∀ ℓ : ℝ, 0 < ℓ → ∀ ν : ℝ, 2 < ν → ∀ x ∈ Ioo (-1 : ℝ) 0,
      OMA.S_mo_496065.gegenbauer ℓ ν x =
        laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x -
          Real.sin (Real.pi * ν) * laplaceBranchCorrection ℓ ν x) :
    (type_of% @OMA.S_mo_496065.main) := by
  apply exact_main_iff_negative_half.mpr
  intro ℓ hl m ν hn x hx
  by_cases hl0 : ℓ = 0
  · subst ℓ
    rw [gegenbauer_zero_order_cos ν x ⟨hx.1,by linarith [hx.2]⟩]
    exact Real.cos_le_one _
  have hlp : 0 < ℓ := lt_of_le_of_ne hl (Ne.symm hl0)
  by_cases hm : m = 0
  · subst m
    have hn' : ν ∈ Icc (0 : ℝ) 1 := by simpa using hn
    exact (gegenbauer_greatest_small_degree hl hn').2 ⟨x,⟨hx.1,by linarith [hx.2]⟩,rfl⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
  have hn2 : 2 ≤ ν := by linarith [hn.1]
  rcases eq_or_lt_of_le hn2 with he | he
  · rw [← he]
    exact gegenbauer_degree_two_le_one hl ⟨hx.1.le,by linarith [hx.2]⟩
  · exact gegenbauer_negative_bound_of_laplace_identity hlp hn hx (hrep ℓ hlp ν he x hx)

end OMA.GegenbauerPreparation


open Set
namespace OMA.GegenbauerPreparation

noncomputable def correctionBase (x t : ℝ) : ℝ := -x-Real.sqrt (1-x^2)*t
noncomputable def correctionBaseFirst (x t : ℝ) : ℝ := -1-(-x/Real.sqrt (1-x^2))*t
noncomputable def correctionBaseSecond (x t : ℝ) : ℝ := t/(Real.sqrt (1-x^2))^3
noncomputable def correctionKernel (ν x t : ℝ) : ℝ := positivePower ν (correctionBase x t)
noncomputable def correctionKernelFirst (ν x t : ℝ) : ℝ :=
  ν*positivePower (ν-1) (correctionBase x t)*correctionBaseFirst x t
noncomputable def correctionKernelSecond (ν x t : ℝ) : ℝ :=
  ν*(ν-1)*positivePower (ν-2) (correctionBase x t)*correctionBaseFirst x t*correctionBaseFirst x t+
    ν*positivePower (ν-1) (correctionBase x t)*correctionBaseSecond x t

lemma hasDerivAt_correctionBase {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => correctionBase u t) (correctionBaseFirst x t) x :=
  (hasDerivAt_id x).neg.sub ((hasDerivAt_circle_sqrt hx).mul_const t)

lemma hasDerivAt_correctionBaseFirst {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => correctionBaseFirst u t) (correctionBaseSecond x t) x := by
  have h := (hasDerivAt_const x (-1 : ℝ)).sub ((hasDerivAt_circle_sqrt_derivative hx).mul_const t)
  convert! h using 1
  dsimp only [correctionBaseSecond]
  ring

lemma hasDerivAt_correctionKernel {ν x : ℝ} (hn : 1 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => correctionKernel ν u t) (correctionKernelFirst ν x t) x :=
  (hasDerivAt_positivePower hn).comp x (hasDerivAt_correctionBase hx t)

lemma hasDerivAt_correctionKernelFirst {ν x : ℝ} (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => correctionKernelFirst ν u t) (correctionKernelSecond ν x t) x := by
  have h := (((hasDerivAt_positivePower_first hn).comp x
    (hasDerivAt_correctionBase hx t)).mul (hasDerivAt_correctionBaseFirst hx t))
  exact h

lemma hasDerivAt_correctionKernel_s {ν : ℝ} (hn : 1 < ν) (x t : ℝ) :
    HasDerivAt (correctionKernel ν x)
      (-Real.sqrt (1-x^2)*ν*positivePower (ν-1) (correctionBase x t)) t := by
  have he : HasDerivAt (correctionBase x) (-Real.sqrt (1-x^2)) t := by
    simpa only [correctionBase,Pi.sub_apply,id_eq,mul_one,zero_sub] using!
      (hasDerivAt_const t (-x)).sub ((hasDerivAt_id t).const_mul (Real.sqrt (1-x^2)))
  have h := (hasDerivAt_positivePower hn).comp t he
  convert! h using 1
  ring

lemma hasDerivAt_correctionKernel_s_first {ν : ℝ} (hn : 2 < ν) (x t : ℝ) :
    HasDerivAt (fun u => -Real.sqrt (1-x^2)*ν*positivePower (ν-1) (correctionBase x u))
      ((Real.sqrt (1-x^2))^2*ν*(ν-1)*positivePower (ν-2) (correctionBase x t)) t := by
  have he : HasDerivAt (correctionBase x) (-Real.sqrt (1-x^2)) t := by
    simpa only [correctionBase,Pi.sub_apply,id_eq,mul_one,zero_sub] using!
      (hasDerivAt_const t (-x)).sub ((hasDerivAt_id t).const_mul (Real.sqrt (1-x^2)))
  have h := (((hasDerivAt_positivePower (by linarith : 1 < ν-1)).comp t he).const_mul
    (-Real.sqrt (1-x^2)*ν))
  convert! h using 1
  rw [show ν-1-1=ν-2 by ring]
  ring

end OMA.GegenbauerPreparation


open Set MeasureTheory Filter Topology
namespace OMA.GegenbauerPreparation

lemma hasDerivAt_integral_compact_rectangle {a b c d x : ℝ}
    (hx : x ∈ Ioo a b) {F F' : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    (hc' : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ Icc c d))
    (hd : ∀ y ∈ Icc a b, ∀ t ∈ Icc c d, HasDerivAt (fun u => F u t) (F' y t) y) :
    HasDerivAt (fun y => ∫ t in Icc c d, F y t) (∫ t in Icc c d, F' x t) x := by
  have hpartial : ∀ y ∈ Icc a b, ContinuousOn (F y) (Icc c d) := by
    intro y hy
    exact hc.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hy,ht⟩)
  have hpartial' : ∀ y ∈ Icc a b, ContinuousOn (F' y) (Icc c d) := by
    intro y hy
    exact hc'.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hy,ht⟩)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc'
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc c d)) (F := F) (F' := F') (s := Ioo a b)
    (bound := fun _ => C) (isOpen_Ioo.mem_nhds hx) ?_
    (hpartial x ⟨hx.1.le,hx.2.le⟩).integrableOn_Icc
    ((hpartial' x ⟨hx.1.le,hx.2.le⟩).aestronglyMeasurable measurableSet_Icc)
    ?_ (integrable_const _) ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hpartial y ⟨hy.1.le,hy.2.le⟩).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro y hy
    exact hC (y,t) ⟨⟨hy.1.le,hy.2.le⟩,ht⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro y hy
    exact hd y ⟨hy.1.le,hy.2.le⟩ t ht

end OMA.GegenbauerPreparation


open Set
namespace OMA.GegenbauerPreparation

lemma correctionKernel_pointwise_ode {ν x : ℝ} (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (ℓ t : ℝ) :
    (1-x^2)*correctionKernelSecond ν x t-(2*ℓ+1)*x*correctionKernelFirst ν x t+
      ν*(ν+2*ℓ)*correctionKernel ν x t =
      (1+t^2)*(ν*(ν-1)*positivePower (ν-2) (correctionBase x t))-
        2*ℓ*t/Real.sqrt (1-x^2)*(ν*positivePower (ν-1) (correctionBase x t)) := by
  let r := Real.sqrt (1-x^2)
  let B := correctionBase x t
  let P := -ν*positivePower (ν-1) B
  let Q := ν*(ν-1)*positivePower (ν-2) B
  have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hr2 : r^2=1-x^2 := Real.sq_sqrt hp.le
  have hs : r^2+x^2=1 := by linarith [hr2]
  have he : x*P+r*t*P=ν*positivePower ν B := by
    have h := positivePower_euler_first (by linarith : 1 < ν) B
    dsimp only [P,B,correctionBase,r] at h ⊢
    nlinarith [h]
  have he2 : x^2*Q+2*x*r*t*Q+(r*t)^2*Q=ν*(ν-1)*positivePower ν B := by
    have h := positivePower_euler_second hn B
    dsimp only [Q,B,correctionBase,r] at h ⊢
    nlinarith [h]
  have h := hyperbolic_homogeneity_gegenbauer_algebra ℓ ν x r t
    (positivePower ν B) P P Q Q Q hr hs he he2 (by ring)
  have hj : (1-x^2)*correctionKernelSecond ν x t-(2*ℓ+1)*x*correctionKernelFirst ν x t+
      ν*(ν+2*ℓ)*correctionKernel ν x t =
      r^2*Q-2*x*r*t*Q+x^2*t^2*Q-t/r*P-(2*ℓ+1)*x*P+
        (2*ℓ+1)*x^2*t/r*P+ν*(ν+2*ℓ)*positivePower ν B := by
    rw [← hr2]
    dsimp only [correctionKernelSecond,correctionKernelFirst,correctionKernel,
      correctionBaseFirst,correctionBaseSecond,P,Q]
    change r^2*(ν*(ν-1)*positivePower (ν-2) B*(-1-(-x/r)*t)*(-1-(-x/r)*t)+
      ν*positivePower (ν-1) B*(t/r^3))-(2*ℓ+1)*x*(ν*positivePower (ν-1) B*(-1-(-x/r)*t))+
      ν*(ν+2*ℓ)*positivePower ν B = _
    field_simp [hr]
    ring
  rw [hj,h]
  dsimp only [Q,P,B,r]
  ring

end OMA.GegenbauerPreparation


open Set
namespace OMA.GegenbauerPreparation

lemma continuous_correctionBase : Continuous (Function.uncurry correctionBase) := by
  unfold correctionBase Function.uncurry
  fun_prop

lemma continuousOn_correctionBaseFirst {s : Set (ℝ×ℝ)}
    (hs : ∀ p ∈ s, p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (Function.uncurry correctionBaseFirst) s := by
  have hc : ContinuousOn (fun p : ℝ×ℝ => Real.sqrt (1-p.1^2)) s := by fun_prop
  have hn : ∀ p ∈ s, Real.sqrt (1-p.1^2) ≠ 0 := by
    intro p hp
    have h := hs p hp
    exact (Real.sqrt_pos.mpr (by nlinarith [h.1,h.2])).ne'
  exact continuousOn_const.sub ((continuousOn_fst.neg.div hc hn).mul continuousOn_snd)

lemma continuousOn_correctionBaseSecond {s : Set (ℝ×ℝ)}
    (hs : ∀ p ∈ s, p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (Function.uncurry correctionBaseSecond) s := by
  have hc : ContinuousOn (fun p : ℝ×ℝ => (Real.sqrt (1-p.1^2))^3) s := by fun_prop
  apply continuousOn_snd.div hc
  intro p hp
  have h := hs p hp
  exact pow_ne_zero _ (Real.sqrt_pos.mpr (by nlinarith [h.1,h.2])).ne'

lemma continuous_correctionKernel {ν : ℝ} (hn : 0 ≤ ν) :
    Continuous (Function.uncurry (correctionKernel ν)) :=
  (continuous_positivePower hn).comp continuous_correctionBase

lemma continuousOn_correctionKernelFirst {ν : ℝ} (hn : 1 ≤ ν) {s : Set (ℝ×ℝ)}
    (hs : ∀ p ∈ s, p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (Function.uncurry (correctionKernelFirst ν)) s := by
  exact (continuousOn_const.mul ((continuous_positivePower (by linarith : 0 ≤ ν-1)).comp
    continuous_correctionBase).continuousOn).mul (continuousOn_correctionBaseFirst hs)

lemma continuousOn_correctionKernelSecond {ν : ℝ} (hn : 2 ≤ ν) {s : Set (ℝ×ℝ)}
    (hs : ∀ p ∈ s, p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (Function.uncurry (correctionKernelSecond ν)) s := by
  have h0 := ((continuous_positivePower (by linarith : 0 ≤ ν-1)).comp continuous_correctionBase).continuousOn (s := s)
  have h1 := ((continuous_positivePower (by linarith : 0 ≤ ν-2)).comp continuous_correctionBase).continuousOn (s := s)
  have hb1 := continuousOn_correctionBaseFirst hs
  have hb2 := continuousOn_correctionBaseSecond hs
  exact ((((continuousOn_const.mul h1).mul hb1).mul hb1).add
    ((continuousOn_const.mul h0).mul hb2))

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

noncomputable def correctionIntegral (ℓ ν M x : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) M, (1+t^2)^(ℓ-1)*correctionKernel ν x t
noncomputable def correctionIntegralVelocity (ℓ ν M x : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) M, (1+t^2)^(ℓ-1)*correctionKernelFirst ν x t
noncomputable def correctionIntegralAcceleration (ℓ ν M x : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) M, (1+t^2)^(ℓ-1)*correctionKernelSecond ν x t

lemma correctionIntegral_derivatives {ν x : ℝ} (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (ℓ M : ℝ) :
    HasDerivAt (correctionIntegral ℓ ν M) (correctionIntegralVelocity ℓ ν M x) x ∧
    HasDerivAt (correctionIntegralVelocity ℓ ν M) (correctionIntegralAcceleration ℓ ν M x) x := by
  let a := (x-1)/2
  let b := (x+1)/2
  have hxJ : x ∈ Ioo a b := by constructor <;> dsimp [a,b] <;> linarith [hx.1,hx.2]
  have hJ : ∀ p ∈ Icc a b ×ˢ Icc (0 : ℝ) M, p.1 ∈ Ioo (-1 : ℝ) 1 := by
    intro p hp
    constructor <;> dsimp [a,b] at * <;> linarith [hp.1.1,hp.1.2,hx.1,hx.2]
  have hw : Continuous (fun p : ℝ×ℝ => (1+p.2^2)^(ℓ-1)) :=
    (continuous_const.add (continuous_snd.pow 2)).rpow_const
      (fun p => Or.inl (ne_of_gt (by positivity : 0 < 1+p.2^2)))
  have hF : ContinuousOn (fun p : ℝ×ℝ => (1+p.2^2)^(ℓ-1)*correctionKernel ν p.1 p.2)
      (Icc a b ×ˢ Icc (0 : ℝ) M) :=
    (hw.mul (continuous_correctionKernel (by linarith : 0 ≤ ν))).continuousOn
  have hF1 := hw.continuousOn.mul (continuousOn_correctionKernelFirst (by linarith : 1 ≤ ν) hJ)
  have hF2 := hw.continuousOn.mul (continuousOn_correctionKernelSecond hn.le hJ)
  have hF1' : ContinuousOn (Function.uncurry (fun y t => (1+t^2)^(ℓ-1)*correctionKernelFirst ν y t))
      (Icc a b ×ˢ Icc (0 : ℝ) M) := by
    simpa only [Function.uncurry,Pi.mul_apply] using! hF1
  have hF2' : ContinuousOn (Function.uncurry (fun y t => (1+t^2)^(ℓ-1)*correctionKernelSecond ν y t))
      (Icc a b ×ˢ Icc (0 : ℝ) M) := by
    simpa only [Function.uncurry,Pi.mul_apply] using! hF2
  constructor
  · apply hasDerivAt_integral_compact_rectangle (c := 0) (d := M)
      (F := fun y t => (1+t^2)^(ℓ-1)*correctionKernel ν y t)
      (F' := fun y t => (1+t^2)^(ℓ-1)*correctionKernelFirst ν y t) hxJ hF hF1'
    intro y hy t ht
    have hy' := hJ (y,t) ⟨hy,ht⟩
    exact (hasDerivAt_correctionKernel (by linarith : 1 < ν) hy' t).const_mul ((1+t^2)^(ℓ-1))
  · apply hasDerivAt_integral_compact_rectangle (c := 0) (d := M)
      (F := fun y t => (1+t^2)^(ℓ-1)*correctionKernelFirst ν y t)
      (F' := fun y t => (1+t^2)^(ℓ-1)*correctionKernelSecond ν y t) hxJ hF1' hF2'
    intro y hy t ht
    have hy' := hJ (y,t) ⟨hy,ht⟩
    exact (hasDerivAt_correctionKernelFirst hn hy' t).const_mul ((1+t^2)^(ℓ-1))

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

lemma correction_hyperbolic_ibp {ν x M : ℝ} (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 0) (hM : 0 ≤ M)
    (hcut : correctionBase x M ≤ 0) (ℓ : ℝ) :
    (∫ t in (0 : ℝ)..M, (1+t^2)^(ℓ-1)*
      ((1+t^2)*(ν*(ν-1)*positivePower (ν-2) (correctionBase x t))-
        2*ℓ*t/Real.sqrt (1-x^2)*(ν*positivePower (ν-1) (correctionBase x t)))) =
      ν*(-x)^(ν-1)/Real.sqrt (1-x^2) := by
  let r := Real.sqrt (1-x^2)
  let g := fun t => -ν/r*positivePower (ν-1) (correctionBase x t)
  let g' := fun t => ν*(ν-1)*positivePower (ν-2) (correctionBase x t)
  have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hec : Continuous (correctionBase x) := by unfold correctionBase; fun_prop
  have hg : Continuous g := continuous_const.mul
    ((continuous_positivePower (by linarith : 0 ≤ ν-1)).comp hec)
  have hg' : Continuous g' := continuous_const.mul
    ((continuous_positivePower (by linarith : 0 ≤ ν-2)).comp hec)
  have hd : ∀ t ∈ Ioo (0 : ℝ) M, HasDerivAt g (g' t) t := by
    intro t ht
    have he : HasDerivAt (correctionBase x) (-r) t := by
      simpa only [correctionBase,Pi.sub_apply,id_eq,mul_one,zero_sub] using!
        (hasDerivAt_const t (-x)).sub ((hasDerivAt_id t).const_mul r)
    have h := ((hasDerivAt_positivePower (by linarith : 1 < ν-1)).comp t he).const_mul (-ν/r)
    convert! h using 1
    dsimp only [g']
    rw [show ν-1-1=ν-2 by ring]
    field_simp [hr]
  have h := hyperbolic_weighted_ibp ℓ hM hg.continuousOn hg'.continuousOn hd
  have hzero : g M=0 := by
    simp only [g,positivePower,max_eq_right hcut,Real.zero_rpow (by linarith : ν-1 ≠ 0),mul_zero]
  rw [hzero,mul_zero,zero_sub] at h
  have h0 : g 0 = -ν/r*(-x)^(ν-1) := by
    simp only [g,positivePower,correctionBase,mul_zero,sub_zero,max_eq_left (by linarith [hx.2] : 0 ≤ -x)]
  rw [h0] at h
  have hi : (fun t : ℝ => (1+t^2)^(ℓ-1)*((1+t^2)*g' t+2*ℓ*t*g t)) =
      (fun t : ℝ => (1+t^2)^(ℓ-1)*
        ((1+t^2)*(ν*(ν-1)*positivePower (ν-2) (correctionBase x t))-
          2*ℓ*t/Real.sqrt (1-x^2)*(ν*positivePower (ν-1) (correctionBase x t)))) := by
    funext t
    dsimp only [g,g',r]
    ring
  rw [hi] at h
  convert! h using 1
  dsimp only [r]
  ring

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

lemma correctionIntegral_inhomogeneous_ode {ν x M : ℝ} (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 0) (hM : 0 ≤ M)
    (hcut : correctionBase x M ≤ 0) (ℓ : ℝ) :
    (1-x^2)*correctionIntegralAcceleration ℓ ν M x-
      (2*ℓ+1)*x*correctionIntegralVelocity ℓ ν M x+
      ν*(ν+2*ℓ)*correctionIntegral ℓ ν M x = ν*(-x)^(ν-1)/Real.sqrt (1-x^2) := by
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have hs : ∀ p ∈ Icc x x ×ˢ Icc (0 : ℝ) M, p.1 ∈ Ioo (-1 : ℝ) 1 := by
    intro p hp
    have he : p.1=x := le_antisymm hp.1.2 hp.1.1
    simpa only [he] using hx'
  have hb : ContinuousOn (fun t : ℝ => (x,t)) (Icc (0 : ℝ) M) := by fun_prop
  have hm : MapsTo (fun t : ℝ => (x,t)) (Icc (0 : ℝ) M) (Icc x x ×ˢ Icc (0 : ℝ) M) :=
    fun t ht => ⟨⟨le_rfl,le_rfl⟩,ht⟩
  have hc0 : ContinuousOn (correctionKernel ν x) (Icc (0 : ℝ) M) := by
    have hglobal := (continuous_correctionKernel (by linarith : 0 ≤ ν)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (x,t)))
    exact hglobal.continuousOn
  have hc1 : ContinuousOn (correctionKernelFirst ν x) (Icc (0 : ℝ) M) := by
    have hj := continuousOn_correctionKernelFirst (s := Icc x x ×ˢ Icc (0 : ℝ) M)
      (by linarith : 1 ≤ ν) hs
    simpa only [Function.uncurry,Function.comp_apply] using! hj.comp hb hm
  have hc2 : ContinuousOn (correctionKernelSecond ν x) (Icc (0 : ℝ) M) := by
    have hj := continuousOn_correctionKernelSecond (s := Icc x x ×ˢ Icc (0 : ℝ) M) hn.le hs
    simpa only [Function.uncurry,Function.comp_apply] using! hj.comp hb hm
  let w := fun t : ℝ => (1+t^2)^(ℓ-1)
  have hw : Continuous w := (continuous_const.add (continuous_id.pow 2)).rpow_const
    (fun t => Or.inl (ne_of_gt (by positivity : 0 < 1+t^2)))
  have hi0 : Integrable (fun t => w t*correctionKernel ν x t) (volume.restrict (Icc (0 : ℝ) M)) :=
    (hw.continuousOn.mul hc0).integrableOn_Icc
  have hi1 : Integrable (fun t => w t*correctionKernelFirst ν x t) (volume.restrict (Icc (0 : ℝ) M)) :=
    (hw.continuousOn.mul hc1).integrableOn_Icc
  have hi2 : Integrable (fun t => w t*correctionKernelSecond ν x t) (volume.restrict (Icc (0 : ℝ) M)) :=
    (hw.continuousOn.mul hc2).integrableOn_Icc
  have heq : (fun t => w t*((1-x^2)*correctionKernelSecond ν x t-
      (2*ℓ+1)*x*correctionKernelFirst ν x t+ν*(ν+2*ℓ)*correctionKernel ν x t)) =
      (fun t => (1-x^2)*(w t*correctionKernelSecond ν x t)-
        ((2*ℓ+1)*x)*(w t*correctionKernelFirst ν x t)+ν*(ν+2*ℓ)*(w t*correctionKernel ν x t)) := by
    funext t
    ring
  have hi : (∫ t in Icc (0 : ℝ) M, w t*((1-x^2)*correctionKernelSecond ν x t-
      (2*ℓ+1)*x*correctionKernelFirst ν x t+ν*(ν+2*ℓ)*correctionKernel ν x t)) =
      (1-x^2)*correctionIntegralAcceleration ℓ ν M x-
        (2*ℓ+1)*x*correctionIntegralVelocity ℓ ν M x+
        ν*(ν+2*ℓ)*correctionIntegral ℓ ν M x := by
    rw [heq]
    have hadd := integral_add ((hi2.const_mul (1-x^2)).sub (hi1.const_mul ((2*ℓ+1)*x)))
      (hi0.const_mul (ν*(ν+2*ℓ)))
    simp only [Pi.sub_apply] at hadd
    rw [hadd]
    have hsub := integral_sub (hi2.const_mul (1-x^2)) (hi1.const_mul ((2*ℓ+1)*x))
    rw [hsub,integral_const_mul,integral_const_mul,integral_const_mul]
    rfl
  rw [← hi]
  have h := correction_hyperbolic_ibp hn hx hM hcut ℓ
  rw [intervalIntegral.integral_of_le hM,← integral_Icc_eq_integral_Ioc] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact congrArg (fun y => w t*y) (correctionKernel_pointwise_ode hn hx' ℓ t)

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

lemma correctionIntegral_eq_cutoff {ν x M : ℝ} (hn : 0 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 0) (hM : 0 ≤ M)
    (hcut : correctionBase x M ≤ 0) (ℓ : ℝ) :
    correctionIntegral ℓ ν M x = ∫ t in (0 : ℝ)..(-x/Real.sqrt (1-x^2)),
      (1+t^2)^(ℓ-1)*correctionKernel ν x t := by
  let r := Real.sqrt (1-x^2)
  let A := -x/r
  let F := fun t : ℝ => (1+t^2)^(ℓ-1)*correctionKernel ν x t
  have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hAM : A ≤ M := by
    apply (div_le_iff₀ hr).mpr
    change -x-r*M ≤ 0 at hcut
    linarith
  have hF : Continuous F := by
    apply Continuous.mul
    · exact (continuous_const.add (continuous_id.pow 2)).rpow_const
        (fun t => Or.inl (ne_of_gt (by positivity : 0 < 1+t^2)))
    · exact (continuous_positivePower hn.le).comp (by unfold correctionBase; fun_prop)
  have hz : (∫ t in A..M, F t)=0 := by
    calc
      _ = ∫ _t in A..M, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        rw [uIoo_of_le hAM] at ht
        have ht' : correctionBase x t ≤ 0 := by
          have hrt : -x ≤ r*t := by simpa only [mul_comm] using (div_le_iff₀ hr).mp ht.1.le
          change -x-r*t ≤ 0
          linarith
        dsimp only [F,correctionKernel,positivePower]
        rw [max_eq_right ht',Real.zero_rpow hn.ne']
        ring
      _ = 0 := by simp
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := A)) (hF.intervalIntegrable (μ := volume) (a := A) (b := M))
  rw [hz,add_zero] at h
  unfold correctionIntegral
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hM]
  exact h.symm

end OMA.GegenbauerPreparation


open Set MeasureTheory
namespace OMA.GegenbauerPreparation

lemma laplaceBranchCorrection_eq_cutoff {ν x : ℝ} (hn : 0 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 0) (ℓ : ℝ) :
    laplaceBranchCorrection ℓ ν x = 2*laplaceNormalizingConstant ℓ *
      ∫ t in (0 : ℝ)..(-x/Real.sqrt (1-x^2)), (1+t^2)^(ℓ-1)*correctionKernel ν x t := by
  let r := Real.sqrt (1-x^2)
  let A := -x/r
  let q := fun u : ℝ => u^ν*(1+(x+u)^2/(1-x^2))^(ℓ-1)
  let F := fun t : ℝ => (1+t^2)^(ℓ-1)*correctionKernel ν x t
  have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r^2=1-x^2 := Real.sq_sqrt hp.le
  have hA : 0 ≤ A := div_nonneg (by linarith [hx.2]) hr.le
  have hc := intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := A) q
    (neg_ne_zero.mpr hr.ne') (-x)
  have he : -x+(-r)*A=0 := by dsimp only [A]; field_simp [hr.ne']; ring
  rw [mul_zero,add_zero,he,intervalIntegral.integral_symm (f := q) 0 (-x)] at hc
  have hc' : (∫ t in (0 : ℝ)..A, q (-x+(-r)*t))=r⁻¹*(∫ u in (0 : ℝ)..(-x),q u) := by
    simpa only [inv_neg,smul_eq_mul,neg_mul_neg] using hc
  have hq : (∫ t in (0 : ℝ)..A, q (-x+(-r)*t))=∫ t in (0 : ℝ)..A,F t := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [uIoo_of_le hA] at ht
    have hu : 0 ≤ -x-r*t := by
      have hh := (le_div_iff₀ hr).mp ht.2.le
      nlinarith [hh]
    have hP : 1+(x+(-x+(-r)*t))^2/(1-x^2)=1+t^2 := by
      rw [← hr2]
      field_simp [hr.ne']
      ring
    change q (-x+(-r)*t)=F t
    dsimp only [q]
    rw [hP]
    dsimp only [F,correctionKernel,positivePower,correctionBase]
    change (-x+(-r)*t)^ν*(1+t^2)^(ℓ-1)=(1+t^2)^(ℓ-1)*(max (-x-r*t) 0)^ν
    rw [max_eq_left hu]
    rw [show -x+(-r)*t=-x-r*t by ring]
    ring
  rw [hq] at hc'
  change (2*laplaceNormalizingConstant ℓ/r)*(∫ u in (0 : ℝ)..(-x),q u)=
    2*laplaceNormalizingConstant ℓ*(∫ t in (0 : ℝ)..A,F t)
  rw [hc']
  ring

lemma laplaceBranchCorrection_eq_fixed_integral {ν x M : ℝ} (hn : 0 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 0) (hM : 0 ≤ M)
    (hcut : correctionBase x M ≤ 0) (ℓ : ℝ) :
    laplaceBranchCorrection ℓ ν x = 2*laplaceNormalizingConstant ℓ*correctionIntegral ℓ ν M x := by
  rw [laplaceBranchCorrection_eq_cutoff hn hx ℓ,correctionIntegral_eq_cutoff hn hx hM hcut ℓ]

end OMA.GegenbauerPreparation


open Set MeasureTheory Filter Topology
namespace OMA.GegenbauerPreparation

lemma correction_uniform_cutoff {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, y ∈ Ioo (-1 : ℝ) 0 ∧ correctionBase y M ≤ 0 := by
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  obtain ⟨s,d,hsN,hd,hbounds⟩ := circle_uniform_neighborhood hx'
  refine ⟨1/d,by positivity,?_⟩
  filter_upwards [hsN,isOpen_Iio.mem_nhds hx.2] with y hy hyneg
  have hy' := (hbounds y hy).1
  refine ⟨⟨hy'.1,hyneg⟩,?_⟩
  have hdiv : 1 ≤ Real.sqrt (1-y^2)/d := (le_div_iff₀ hd).mpr (by simpa using (hbounds y hy).2)
  unfold correctionBase
  rw [mul_one_div]
  linarith [hy'.1]

lemma laplaceBranchCorrection_differential_data {ν x : ℝ} (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 0) (ℓ : ℝ) :
    DifferentiableAt ℝ (laplaceBranchCorrection ℓ ν) x ∧
    DifferentiableAt ℝ (deriv (laplaceBranchCorrection ℓ ν)) x ∧
    (1-x^2)*deriv (deriv (laplaceBranchCorrection ℓ ν)) x-
      (2*ℓ+1)*x*deriv (laplaceBranchCorrection ℓ ν) x+
      ν*(ν+2*ℓ)*laplaceBranchCorrection ℓ ν x =
      2*laplaceNormalizingConstant ℓ*ν*(-x)^(ν-1)/Real.sqrt (1-x^2) := by
  obtain ⟨M,hM,hcut⟩ := correction_uniform_cutoff hx
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have hcutx := hcut.self_of_nhds
  have he : laplaceBranchCorrection ℓ ν =ᶠ[𝓝 x]
      (fun y => 2*laplaceNormalizingConstant ℓ*correctionIntegral ℓ ν M y) := by
    filter_upwards [hcut] with y hy
    exact laplaceBranchCorrection_eq_fixed_integral (by linarith : 0 < ν) hy.1 hM hy.2 ℓ
  have hI := correctionIntegral_derivatives hn hx' ℓ M
  have hfirst := (hI.1.const_mul (2*laplaceNormalizingConstant ℓ)).congr_of_eventuallyEq he
  have hev : deriv (laplaceBranchCorrection ℓ ν) =ᶠ[𝓝 x]
      (fun y => 2*laplaceNormalizingConstant ℓ*correctionIntegralVelocity ℓ ν M y) := by
    apply he.deriv.trans
    filter_upwards [hcut] with y hy
    exact ((correctionIntegral_derivatives hn ⟨hy.1.1,by linarith [hy.1.2]⟩ ℓ M).1.const_mul
      (2*laplaceNormalizingConstant ℓ)).deriv
  have hsecond := (hI.2.const_mul (2*laplaceNormalizingConstant ℓ)).congr_of_eventuallyEq hev
  refine ⟨hfirst.differentiableAt,hsecond.differentiableAt,?_⟩
  rw [hfirst.deriv,hsecond.deriv,he.self_of_nhds]
  have h := correctionIntegral_inhomogeneous_ode hn hx hM hcutx.2 ℓ
  linear_combination 2*laplaceNormalizingConstant ℓ*h

end OMA.GegenbauerPreparation


open Set MeasureTheory Filter Topology
namespace OMA.GegenbauerPreparation

noncomputable def regularizedCorrection (ℓ ν x : ℝ) : ℝ :=
  if x < 0 then laplaceBranchCorrection ℓ ν x else 0

lemma correction_uniform_cutoff_full {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, y ∈ Ioo (-1 : ℝ) 1 ∧ correctionBase y M ≤ 0 := by
  obtain ⟨s,d,hsN,hd,hbounds⟩ := circle_uniform_neighborhood hx
  refine ⟨1/d,by positivity,?_⟩
  filter_upwards [hsN] with y hy
  have hy' := (hbounds y hy).1
  refine ⟨hy',?_⟩
  have hdiv : 1 ≤ Real.sqrt (1-y^2)/d := (le_div_iff₀ hd).mpr (by simpa using (hbounds y hy).2)
  unfold correctionBase
  rw [mul_one_div]
  linarith [hy'.1]

lemma regularizedCorrection_eq_fixed {ν x M : ℝ} (hn : 0 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hM : 0 ≤ M) (hcut : correctionBase x M ≤ 0) (ℓ : ℝ) :
    regularizedCorrection ℓ ν x=2*laplaceNormalizingConstant ℓ*correctionIntegral ℓ ν M x := by
  by_cases hx0 : x < 0
  · rw [regularizedCorrection,if_pos hx0]
    exact laplaceBranchCorrection_eq_fixed_integral hn ⟨hx.1,hx0⟩ hM hcut ℓ
  · have hx0' : 0 ≤ x := le_of_not_gt hx0
    rw [regularizedCorrection,if_neg hx0]
    have hi : correctionIntegral ℓ ν M x=0 := by
      unfold correctionIntegral
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have he : correctionBase x t ≤ 0 := by
        unfold correctionBase
        nlinarith [mul_nonneg (Real.sqrt_nonneg (1-x^2)) ht.1]
      simp only [correctionKernel,positivePower,max_eq_right he,Real.zero_rpow hn.ne',mul_zero]
    rw [hi,mul_zero]

lemma regularizedCorrection_local_data {ν x : ℝ} (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (ℓ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ correctionBase x M ≤ 0 ∧
      regularizedCorrection ℓ ν x=2*laplaceNormalizingConstant ℓ*correctionIntegral ℓ ν M x ∧
      HasDerivAt (regularizedCorrection ℓ ν)
        (2*laplaceNormalizingConstant ℓ*correctionIntegralVelocity ℓ ν M x) x ∧
      HasDerivAt (deriv (regularizedCorrection ℓ ν))
        (2*laplaceNormalizingConstant ℓ*correctionIntegralAcceleration ℓ ν M x) x := by
  obtain ⟨M,hM,hcut⟩ := correction_uniform_cutoff_full hx
  have he : regularizedCorrection ℓ ν =ᶠ[𝓝 x]
      (fun y => 2*laplaceNormalizingConstant ℓ*correctionIntegral ℓ ν M y) := by
    filter_upwards [hcut] with y hy
    exact regularizedCorrection_eq_fixed (by linarith : 0 < ν) hy.1 hM hy.2 ℓ
  have hI := correctionIntegral_derivatives hn hx ℓ M
  have hfirst := (hI.1.const_mul (2*laplaceNormalizingConstant ℓ)).congr_of_eventuallyEq he
  have hev : deriv (regularizedCorrection ℓ ν) =ᶠ[𝓝 x]
      (fun y => 2*laplaceNormalizingConstant ℓ*correctionIntegralVelocity ℓ ν M y) := by
    apply he.deriv.trans
    filter_upwards [hcut] with y hy
    exact ((correctionIntegral_derivatives hn hy.1 ℓ M).1.const_mul
      (2*laplaceNormalizingConstant ℓ)).deriv
  have hsecond := (hI.2.const_mul (2*laplaceNormalizingConstant ℓ)).congr_of_eventuallyEq hev
  exact ⟨M,hM,hcut.self_of_nhds.2,he.self_of_nhds,hfirst,hsecond⟩

lemma correctionKernel_jets_zero {ν x t : ℝ} (hn : 2 < ν)
    (he : correctionBase x t ≤ 0) :
    correctionKernel ν x t=0 ∧ correctionKernelFirst ν x t=0 ∧ correctionKernelSecond ν x t=0 := by
  simp only [correctionKernel,correctionKernelFirst,correctionKernelSecond,positivePower,
    max_eq_right he,Real.zero_rpow (by linarith : ν ≠ 0),
    Real.zero_rpow (by linarith : ν-1 ≠ 0),Real.zero_rpow (by linarith : ν-2 ≠ 0),
    mul_zero,zero_mul,add_zero,and_self]

lemma correctionIntegral_jets_zero {ν x : ℝ} (hn : 2 < ν) (hx : 0 ≤ x) (ℓ M : ℝ) :
    correctionIntegral ℓ ν M x=0 ∧ correctionIntegralVelocity ℓ ν M x=0 ∧
      correctionIntegralAcceleration ℓ ν M x=0 := by
  have hz : ∀ t ∈ Icc (0 : ℝ) M, correctionKernel ν x t=0 ∧ correctionKernelFirst ν x t=0 ∧
      correctionKernelSecond ν x t=0 := by
    intro t ht
    apply correctionKernel_jets_zero hn
    unfold correctionBase
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1-x^2)) ht.1]
  refine ⟨?_,?_,?_⟩
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [(hz t ht).1,mul_zero]
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [(hz t ht).2.1,mul_zero]
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [(hz t ht).2.2,mul_zero]

lemma regularizedCorrection_differential_data {ν x : ℝ} (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (ℓ : ℝ) :
    DifferentiableAt ℝ (regularizedCorrection ℓ ν) x ∧
    DifferentiableAt ℝ (deriv (regularizedCorrection ℓ ν)) x ∧
    (1-x^2)*deriv (deriv (regularizedCorrection ℓ ν)) x-
      (2*ℓ+1)*x*deriv (regularizedCorrection ℓ ν) x+
      ν*(ν+2*ℓ)*regularizedCorrection ℓ ν x =
      if x<0 then 2*laplaceNormalizingConstant ℓ*ν*(-x)^(ν-1)/Real.sqrt (1-x^2) else 0 := by
  obtain ⟨M,hM,hcut,he,hfirst,hsecond⟩ := regularizedCorrection_local_data hn hx ℓ
  refine ⟨hfirst.differentiableAt,hsecond.differentiableAt,?_⟩
  rw [hfirst.deriv,hsecond.deriv,he]
  by_cases hx0 : x < 0
  · rw [if_pos hx0]
    have h := correctionIntegral_inhomogeneous_ode hn ⟨hx.1,hx0⟩ hM hcut ℓ
    linear_combination 2*laplaceNormalizingConstant ℓ*h
  · rw [if_neg hx0]
    obtain ⟨h0,h1,h2⟩ := correctionIntegral_jets_zero hn (le_of_not_gt hx0) ℓ M
    rw [h0,h1,h2]
    ring

end OMA.GegenbauerPreparation


open Set Filter Topology
namespace OMA.GegenbauerPreparation

noncomputable def laplaceSolution (ℓ ν x : ℝ) : ℝ :=
  laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x-Real.sin (Real.pi*ν)*regularizedCorrection ℓ ν x

lemma hasDerivAt_deriv_laplaceAverage {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 ≤ ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν))
      (laplaceAverageAcceleration (gegenbauerLaplaceMeasure ℓ) ν x) x := by
  have he : deriv (laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν) =ᶠ[𝓝 x]
      laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_laplaceAverage hl (by linarith) hy).deriv
  exact (hasDerivAt_laplaceAverageVelocity hl hn hx).congr_of_eventuallyEq he

lemma hasDerivAt_laplaceSolution {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (laplaceSolution ℓ ν)
      (laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν x-
        Real.sin (Real.pi*ν)*deriv (regularizedCorrection ℓ ν) x) x := by
  exact (hasDerivAt_laplaceAverage hl (by linarith) hx).sub
    ((regularizedCorrection_differential_data hn hx ℓ).1.hasDerivAt.const_mul (Real.sin (Real.pi*ν)))

lemma hasDerivAt_deriv_laplaceSolution {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (laplaceSolution ℓ ν))
      (laplaceAverageAcceleration (gegenbauerLaplaceMeasure ℓ) ν x-
        Real.sin (Real.pi*ν)*deriv (deriv (regularizedCorrection ℓ ν)) x) x := by
  have he : deriv (laplaceSolution ℓ ν) =ᶠ[𝓝 x]
      (fun y => laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν y-
        Real.sin (Real.pi*ν)*deriv (regularizedCorrection ℓ ν) y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_laplaceSolution hl hn hy).deriv
  exact ((hasDerivAt_laplaceAverageVelocity hl hn.le hx).sub
    ((regularizedCorrection_differential_data hn hx ℓ).2.1.hasDerivAt.const_mul
      (Real.sin (Real.pi*ν)))).congr_of_eventuallyEq he

lemma laplaceSolution_differential_equation {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1-x^2)*deriv (deriv (laplaceSolution ℓ ν)) x-
      (2*ℓ+1)*x*deriv (laplaceSolution ℓ ν) x+ν*(ν+2*ℓ)*laplaceSolution ℓ ν x=0 := by
  rw [(hasDerivAt_laplaceSolution hl hn hx).deriv,
    (hasDerivAt_deriv_laplaceSolution hl hn hx).deriv]
  unfold laplaceSolution
  have ha := laplaceAverage_operator_boundary hl hn.le hx
  have hb := (regularizedCorrection_differential_data hn hx ℓ).2.2
  by_cases hx0 : x < 0
  · rw [if_pos hx0] at hb
    rw [powerFirst_normal_at_negative hx0 ν] at ha
    linear_combination ha-Real.sin (Real.pi*ν)*hb
  · rw [if_neg hx0] at hb
    rw [powerFirst_normal_at_nonneg (le_of_not_gt hx0) ν] at ha
    linear_combination ha-Real.sin (Real.pi*ν)*hb

end OMA.GegenbauerPreparation


open Set MeasureTheory Filter Topology
namespace OMA.GegenbauerPreparation

noncomputable def angularLaplaceBase (θ t : ℝ) : ℂ :=
  (Real.cos θ : ℂ)+Complex.I*((Real.sin θ*t : ℝ) : ℂ)
noncomputable def angularLaplaceBaseVelocity (θ t : ℝ) : ℂ :=
  (-Real.sin θ : ℂ)+Complex.I*((Real.cos θ*t : ℝ) : ℂ)

lemma angularLaplaceBase_norm_le_one (θ : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖angularLaplaceBase θ t‖ ≤ 1 := by
  have ht2 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have h := Complex.sq_norm (angularLaplaceBase θ t)
  have hre : (angularLaplaceBase θ t).re=Real.cos θ := by simp only [angularLaplaceBase,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  have him : (angularLaplaceBase θ t).im=Real.sin θ*t := by simp only [angularLaplaceBase,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,neg_zero]
  rw [Complex.normSq_apply,hre,him] at h
  nlinarith [Real.sin_sq_add_cos_sq θ,norm_nonneg (angularLaplaceBase θ t),
    mul_le_mul_of_nonneg_left ht2 (sq_nonneg (Real.sin θ))]

lemma angularLaplaceBaseVelocity_norm_le_one (θ : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖angularLaplaceBaseVelocity θ t‖ ≤ 1 := by
  have ht2 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have h := Complex.sq_norm (angularLaplaceBaseVelocity θ t)
  have hre : (angularLaplaceBaseVelocity θ t).re= -Real.sin θ := by simp only [angularLaplaceBaseVelocity,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  have him : (angularLaplaceBaseVelocity θ t).im=Real.cos θ*t := by simp only [angularLaplaceBaseVelocity,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,neg_zero]
  rw [Complex.normSq_apply,hre,him] at h
  nlinarith [Real.sin_sq_add_cos_sq θ,norm_nonneg (angularLaplaceBaseVelocity θ t),
    mul_le_mul_of_nonneg_left ht2 (sq_nonneg (Real.cos θ))]

lemma angularLaplaceVelocity_norm_bound {ν : ℝ} (hn : 1 ≤ ν) (θ : ℝ)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖(powerFirst ν (angularLaplaceBase θ t)*angularLaplaceBaseVelocity θ t).re‖ ≤ ν := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact (mul_le_mul (norm_powerFirst_le hn (angularLaplaceBase_norm_le_one θ ht))
    (angularLaplaceBaseVelocity_norm_le_one θ ht) (norm_nonneg _) (by linarith)).trans_eq (mul_one ν)

lemma angularLaplaceAverage_limit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) {ν : ℝ} (hn : 0 ≤ ν) :
    Tendsto (fun θ => ∫ t, (angularLaplaceBase θ t ^ (ν : ℂ)).re ∂μ) (𝓝 (0 : ℝ)) (𝓝 1) := by
  have hm : ∀ θ : ℝ, Measurable (fun t => (angularLaplaceBase θ t ^ (ν : ℂ)).re) := by
    intro θ
    apply Complex.measurable_re.comp
    apply (measurable_complex_real_power ν).comp
    unfold angularLaplaceBase
    fun_prop
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0 : ℝ))
    (F := fun θ t => (angularLaplaceBase θ t ^ (ν : ℂ)).re) (f := fun _ => (1 : ℝ))
    (fun _ => (1 : ℝ)) (Eventually.of_forall fun θ => (hm θ).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using h
  · apply Eventually.of_forall
    intro θ
    filter_upwards [hs] with t ht
    apply (Complex.abs_re_le_norm _).trans
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_one (norm_nonneg _) (angularLaplaceBase_norm_le_one θ ht) hn
  · filter_upwards [] with t
    have hz : Continuous (fun θ => angularLaplaceBase θ t) := by unfold angularLaplaceBase; fun_prop
    have hc : ContinuousAt (fun z : ℂ => z^(ν : ℂ)) (angularLaplaceBase 0 t) :=
      continuousAt_cpow_const (by left; simp [angularLaplaceBase])
    have hh := Complex.continuous_re.continuousAt.comp (hc.comp (f := fun θ => angularLaplaceBase θ t) (hz.continuousAt (x := 0)))
    simpa only [ContinuousAt,Function.comp_apply,angularLaplaceBase,Real.cos_zero,Real.sin_zero,Complex.ofReal_one,
      Complex.ofReal_zero,zero_mul,mul_zero,add_zero,Complex.one_cpow,Complex.one_re] using! hh

lemma angularLaplaceVelocity_limit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) {ν : ℝ} (hn : 1 ≤ ν) :
    Tendsto (fun θ => ∫ t, (powerFirst ν (angularLaplaceBase θ t)*angularLaplaceBaseVelocity θ t).re ∂μ)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hm : ∀ θ : ℝ, Measurable (fun t => (powerFirst ν (angularLaplaceBase θ t)*
      angularLaplaceBaseVelocity θ t).re) := by
    intro θ
    apply Complex.measurable_re.comp
    apply Measurable.mul
    · apply (measurable_powerFirst ν).comp
      unfold angularLaplaceBase
      fun_prop
    · unfold angularLaplaceBaseVelocity
      fun_prop
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0 : ℝ))
    (F := fun θ t => (powerFirst ν (angularLaplaceBase θ t)*angularLaplaceBaseVelocity θ t).re)
    (f := fun _ => (0 : ℝ)) (fun _ => ν)
    (Eventually.of_forall fun θ => (hm θ).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · simpa only [integral_zero] using h
  · apply Eventually.of_forall
    intro θ
    exact hs.mono (fun t ht => angularLaplaceVelocity_norm_bound hn θ ht)
  · filter_upwards [] with t
    have hz : Continuous (fun θ => angularLaplaceBase θ t) := by unfold angularLaplaceBase; fun_prop
    have hv : Continuous (fun θ => angularLaplaceBaseVelocity θ t) := by unfold angularLaplaceBaseVelocity; fun_prop
    have hp : ContinuousAt (powerFirst ν) (angularLaplaceBase 0 t) :=
      (hasDerivAt_complex_powerFirst ν (by left; simp [angularLaplaceBase])).continuousAt
    have hh := Complex.continuous_re.continuousAt.comp ((hp.comp (f := fun θ => angularLaplaceBase θ t) (hz.continuousAt (x := 0))).mul (hv.continuousAt (x := 0)))
    change Tendsto (fun θ => (powerFirst ν (angularLaplaceBase θ t)*angularLaplaceBaseVelocity θ t).re)
      (𝓝 (0 : ℝ)) (𝓝 ((powerFirst ν (angularLaplaceBase 0 t)*angularLaplaceBaseVelocity 0 t).re)) at hh
    have hz0 : (powerFirst ν (angularLaplaceBase 0 t)*angularLaplaceBaseVelocity 0 t).re=0 := by
      simp [powerFirst,angularLaplaceBase,angularLaplaceBaseVelocity,Complex.mul_re,Complex.mul_im]
    rw [hz0] at hh
    exact hh


end OMA.GegenbauerPreparation


open Set Filter Topology
namespace OMA.GegenbauerPreparation

lemma ode_zero_of_soninEnergy_limit {ℓ k : ℝ} (hl : 0 ≤ ℓ) (hk : 0 < k)
    {y v : ℝ → ℝ}
    (hy : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt y (v x) x)
    (hv : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ a : ℝ, HasDerivAt v a x ∧
      (1-x^2)*a-(2*ℓ+1)*x*v x+k*y x=0)
    (hlim : Tendsto (soninEnergy k y v) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, y x=0 := by
  have he : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (soninEnergy k y v) (4*ℓ*x*v x^2) x := by
    intro x hx
    obtain ⟨a,hva,hode⟩ := hv x hx
    exact hasDerivAt_soninEnergy (hy x hx) hva hode
  have hm : MonotoneOn (soninEnergy k y v) (Ioo (0 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
      (f' := fun x => 4*ℓ*x*v x^2)
    · intro x hx
      exact (he x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (he x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) hx.1.le) (sq_nonneg _)
  intro x hx
  have hb : soninEnergy k y v x ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx.2)] with z hz1 hzx
    have hzx' : x < z := hzx
    exact hm hx ⟨lt_trans hx.1 hzx',hz1⟩ hzx'.le
  have hs := soninEnergy_nonneg_difference (y := y) (v := v) (k := k)
    (show x ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hx.1],hx.2.le⟩)
  have hsquare : y x^2 ≤ 0 := (mul_le_mul_iff_right₀ hk).mp (by nlinarith [hs,hb])
  nlinarith [sq_nonneg (y x)]

end OMA.GegenbauerPreparation


open Set MeasureTheory Filter Topology
namespace OMA.GegenbauerPreparation

lemma angularLaplaceBase_arccos {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    angularLaplaceBase (Real.arccos x) t=laplaceBase x t := by
  simp only [angularLaplaceBase,laplaceBase,Real.cos_arccos hx.1 hx.2,Real.sin_arccos]

lemma angularLaplaceBaseVelocity_arccos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    angularLaplaceBaseVelocity (Real.arccos x) t=
      ((-Real.sqrt (1-x^2) : ℝ) : ℂ)*laplaceBaseFirst x t := by
  have hr : Real.sqrt (1-x^2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hx.1,hx.2])).ne'
  apply Complex.ext <;>
    simp only [angularLaplaceBaseVelocity,laplaceBaseFirst,Real.cos_arccos hx.1.le hx.2.le,
      Real.sin_arccos,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,
      Complex.neg_re,Complex.neg_im,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero] <;>
    field_simp [hr] <;> ring

lemma angularIntegral_arccos_eq_average (μ : Measure ℝ) (ν : ℝ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    (∫ t, (angularLaplaceBase (Real.arccos x) t ^ (ν : ℂ)).re ∂μ)=laplaceAverage μ ν x := by
  rw [laplaceAverage_eq_base_integral]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [angularLaplaceBase_arccos hx t]

lemma angularVelocity_arccos_eq_average (μ : Measure ℝ) (ν : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (∫ t, (powerFirst ν (angularLaplaceBase (Real.arccos x) t)*
      angularLaplaceBaseVelocity (Real.arccos x) t).re ∂μ)=
      -Real.sqrt (1-x^2)*laplaceAverageVelocity μ ν x := by
  have he : (fun t => (powerFirst ν (angularLaplaceBase (Real.arccos x) t)*
      angularLaplaceBaseVelocity (Real.arccos x) t).re) =
      (fun t => -Real.sqrt (1-x^2)*(powerFirst ν (laplaceBase x t)*laplaceBaseFirst x t).re) := by
    funext t
    rw [angularLaplaceBase_arccos ⟨hx.1.le,hx.2.le⟩ t,angularLaplaceBaseVelocity_arccos hx t]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
      add_zero,sub_zero]
    ring
  rw [he,integral_const_mul]
  rfl

lemma laplaceAverage_limit_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) {ν : ℝ} (hn : 0 ≤ ν) :
    Tendsto (laplaceAverage μ ν) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have ht : Tendsto Real.arccos (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [Real.arccos_one] using
      (Real.continuous_arccos.tendsto 1).mono_left nhdsWithin_le_nhds
  have h := (angularLaplaceAverage_limit hs hn).comp ht
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ)<1))] with x hx1 hx0
  exact (angularIntegral_arccos_eq_average μ ν ⟨by linarith [show 0<x from hx0],le_of_lt hx1⟩)

lemma laplaceAverage_weightedVelocity_limit_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1) {ν : ℝ} (hn : 1 ≤ ν) :
    Tendsto (fun x => Real.sqrt (1-x^2)*laplaceAverageVelocity μ ν x)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have ht : Tendsto Real.arccos (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [Real.arccos_one] using
      (Real.continuous_arccos.tendsto 1).mono_left nhdsWithin_le_nhds
  have h := ((angularLaplaceVelocity_limit hs hn).comp ht).neg
  simp only [neg_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ)<1))] with x hx1 hx0
  dsimp only [Function.comp_apply]
  rw [angularVelocity_arccos_eq_average μ ν ⟨by linarith [show 0<x from hx0],hx1⟩]
  ring

end OMA.GegenbauerPreparation


open Set MeasureTheory Filter Topology
namespace OMA.GegenbauerPreparation

lemma laplaceAverage_eq_gegenbauer_positive {ℓ ν : ℝ} (hl : 0 < ℓ) (hn : 2 ≤ ν) :
    ∀ x ∈ Ioo (0 : ℝ) 1, laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x=
      OMA.S_mo_496065.gegenbauer ℓ ν x := by
  haveI := gegenbauerLaplaceMeasure_probability hl
  let y := fun x => laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x-OMA.S_mo_496065.gegenbauer ℓ ν x
  let v := fun x => laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν x-gegenbauerVelocity ℓ ν x
  let k := ν*(ν+2*ℓ)
  have hk : 0 < k := mul_pos (by linarith) (by linarith)
  have hc1 : (1 : ℝ) ∈ Ioo (-1 : ℝ) 3 := by constructor <;> norm_num
  have hi := laplaceAverage_limit_one (gegenbauerLaplaceMeasure_support ℓ) (by linarith : 0 ≤ ν)
  have hf : Tendsto (OMA.S_mo_496065.gegenbauer ℓ ν) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa only [normalized_at_one] using
      (hasDerivAt_gegenbauer hl.le hc1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hyLim : Tendsto y (𝓝[<] (1 : ℝ)) (𝓝 0) := by simpa only [sub_self] using hi.sub hf
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (1-x^2)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => Real.sqrt (1-x^2)) := by fun_prop
    simpa only [one_pow,sub_self,Real.sqrt_zero] using hc.tendsto 1 |>.mono_left nhdsWithin_le_nhds
  have hvC := (hasDerivAt_gegenbauerVelocity (ν := ν) hl.le hc1).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hvC0 : Tendsto (fun x => Real.sqrt (1-x^2)*gegenbauerVelocity ℓ ν x)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by simpa only [zero_mul] using hsqrt.mul hvC
  have hvI := laplaceAverage_weightedVelocity_limit_one (gegenbauerLaplaceMeasure_support ℓ) (by linarith : 1 ≤ ν)
  have hvLim : Tendsto (fun x => Real.sqrt (1-x^2)*v x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have he : (fun x => Real.sqrt (1-x^2)*v x)=
        (fun x => Real.sqrt (1-x^2)*laplaceAverageVelocity (gegenbauerLaplaceMeasure ℓ) ν x-
          Real.sqrt (1-x^2)*gegenbauerVelocity ℓ ν x) := by funext x; dsimp only [v]; ring
    rw [he]
    simpa only [sub_self] using hvI.sub hvC0
  have heLim : Tendsto (soninEnergy k y v) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun x => k*y x^2+(Real.sqrt (1-x^2)*v x)^2)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero,mul_zero,add_zero] using (hyLim.pow 2).const_mul k |>.add (hvLim.pow 2)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ)<1))] with x hx1 hx0
    have hx0' : 0 < x := hx0
    have hx1' : x < 1 := hx1
    unfold soninEnergy
    rw [mul_pow,Real.sq_sqrt (by nlinarith : 0 ≤ 1-x^2)]
  have hzero : ∀ x ∈ Ioo (0 : ℝ) 1, y x=0 := by
    apply ode_zero_of_soninEnergy_limit hl.le hk ?_ ?_ heLim
    · intro x hx
      exact (hasDerivAt_laplaceAverage hl (by linarith) ⟨by linarith [hx.1],hx.2⟩).sub
        (hasDerivAt_gegenbauer hl.le ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    · intro x hx
      refine ⟨laplaceAverageAcceleration (gegenbauerLaplaceMeasure ℓ) ν x-gegenbauerAcceleration ℓ ν x,?_,?_⟩
      · exact (hasDerivAt_laplaceAverageVelocity hl hn ⟨by linarith [hx.1],hx.2⟩).sub
          (hasDerivAt_gegenbauerVelocity hl.le ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      · have hiODE := laplaceAverage_homogeneous_ode hl hn hx
        have hcODE := gegenbauer_differential_equation (ν := ν) hl.le
          (show x ∈ Ioo (-1 : ℝ) 3 from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
        dsimp only [k,y,v]
        linear_combination hiODE-hcODE
  intro x hx
  have h := hzero x hx
  exact sub_eq_zero.mp h

lemma laplaceSolution_eq_gegenbauer_positive {ℓ ν : ℝ} (hl : 0 < ℓ) (hn : 2 < ν)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    laplaceSolution ℓ ν x=OMA.S_mo_496065.gegenbauer ℓ ν x := by
  unfold laplaceSolution regularizedCorrection
  rw [if_neg (by linarith [hx.1] : ¬x<0),mul_zero,sub_zero]
  exact laplaceAverage_eq_gegenbauer_positive hl hn.le x hx

end OMA.GegenbauerPreparation


open Set Filter Topology
namespace OMA.GegenbauerPreparation

noncomputable def gegenbauerLinearP (ℓ ν t : ℝ) : ℝ := -(ν*(ν+2*ℓ))/(1-t^2)
noncomputable def gegenbauerLinearQ (ℓ t : ℝ) : ℝ := (2*ℓ+1)*t/(1-t^2)

lemma continuousOn_gegenbauerLinearP (ℓ ν : ℝ) :
    ContinuousOn (gegenbauerLinearP ℓ ν) (Ioo (-1 : ℝ) 1) := by
  apply continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
  intro t ht
  exact ne_of_gt (by nlinarith [ht.1,ht.2] : 0 < 1-t^2)

lemma continuousOn_gegenbauerLinearQ (ℓ : ℝ) :
    ContinuousOn (gegenbauerLinearQ ℓ) (Ioo (-1 : ℝ) 1) := by
  apply (continuousOn_const.mul continuousOn_id).div (continuousOn_const.sub (continuousOn_id.pow 2))
  intro t ht
  exact ne_of_gt (by nlinarith [ht.1,ht.2] : 0 < 1-t^2)

lemma hasDerivAt_laplaceSolution_linear_first {ℓ ν t : ℝ} (hl : 0 < ℓ) (hn : 2 < ν)
    (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (laplaceSolution ℓ ν) (deriv (laplaceSolution ℓ ν) t) t :=
  (hasDerivAt_laplaceSolution hl hn ht).differentiableAt.hasDerivAt

lemma hasDerivAt_laplaceSolution_linear_second {ℓ ν t : ℝ} (hl : 0 < ℓ) (hn : 2 < ν)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (laplaceSolution ℓ ν))
      (gegenbauerLinearP ℓ ν t*laplaceSolution ℓ ν t+
        gegenbauerLinearQ ℓ t*deriv (laplaceSolution ℓ ν) t) t := by
  have hd := (hasDerivAt_deriv_laplaceSolution hl hn ht).differentiableAt.hasDerivAt
  have he := laplaceSolution_differential_equation hl hn ht
  have hnz : 1-t^2 ≠ 0 := ne_of_gt (by nlinarith [ht.1,ht.2] : 0 < 1-t^2)
  convert! hd using 1
  unfold gegenbauerLinearP gegenbauerLinearQ
  field_simp [hnz]
  nlinarith [he]

lemma hasDerivAt_gegenbauer_linear_second {ℓ ν t : ℝ} (hl : 0 ≤ ℓ)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (gegenbauerVelocity ℓ ν)
      (gegenbauerLinearP ℓ ν t*OMA.S_mo_496065.gegenbauer ℓ ν t+
        gegenbauerLinearQ ℓ t*gegenbauerVelocity ℓ ν t) t := by
  have ht' : t ∈ Ioo (-1 : ℝ) 3 := ⟨ht.1,by linarith [ht.2]⟩
  have hd := hasDerivAt_gegenbauerVelocity (ν := ν) hl ht'
  have he := gegenbauer_differential_equation (ν := ν) hl ht'
  have hnz : 1-t^2 ≠ 0 := ne_of_gt (by nlinarith [ht.1,ht.2] : 0 < 1-t^2)
  convert! hd using 1
  unfold gegenbauerLinearP gegenbauerLinearQ
  field_simp [hnz]
  nlinarith [he]

lemma laplaceSolution_derivative_eq_positive {ℓ ν t : ℝ} (hl : 0 < ℓ) (hn : 2 < ν)
    (ht : t ∈ Ioo (0 : ℝ) 1) : deriv (laplaceSolution ℓ ν) t=gegenbauerVelocity ℓ ν t := by
  have he : laplaceSolution ℓ ν =ᶠ[𝓝 t] OMA.S_mo_496065.gegenbauer ℓ ν := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact laplaceSolution_eq_gegenbauer_positive hl hn hx
  have h := he.deriv_eq
  rw [(hasDerivAt_gegenbauer (ν := ν) hl.le
    (show t ∈ Ioo (-1 : ℝ) 3 from ⟨by linarith [ht.1],by linarith [ht.2]⟩)).deriv] at h
  exact h

end OMA.GegenbauerPreparation


open Set Filter Topology
open scoped NNReal
namespace OMA.GegenbauerPreparation

lemma second_order_unique_compact {a b t₀ : ℝ} {p q f f' g g' : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (ht₀ : t₀ ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f' (p t*f t+q t*f' t) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Ioo a b, HasDerivAt g' (p t*g t+q t*g' t) t)
    (he : f t₀=g t₀) (he' : f' t₀=g' t₀) : EqOn f g (Ioo a b) := by
  let L : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (p t • ContinuousLinearMap.fst ℝ ℝ ℝ + q t • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ContinuousOn L (Icc a b) := by
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      (continuousOn_const.prodMk ((hp.smul continuousOn_const).add (hq.smul continuousOn_const)))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hLip : ∀ t ∈ Ioo a b, LipschitzOnWith K (L t) univ := by
    intro t ht
    apply ((L t).lipschitz.weaken ?_).lipschitzOnWith
    change ‖L t‖ ≤ max C 0
    exact (hC t ⟨ht.1.le,ht.2.le⟩).trans (le_max_left _ _)
  have hEq := ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) hLip ht₀
    (f := fun t => (f t,f' t)) (g := fun t => (g t,g' t))
    (fun t ht => ⟨by simpa [L] using (hf t ht).prodMk (hf' t ht), mem_univ _⟩)
    (fun t ht => ⟨by simpa [L] using (hg t ht).prodMk (hg' t ht), mem_univ _⟩)
    (by simp only [he,he'])
  intro t ht
  exact congrArg Prod.fst (hEq ht)

end OMA.GegenbauerPreparation


open Set Filter Topology
namespace OMA.GegenbauerPreparation

lemma laplaceSolution_eq_gegenbauer {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    laplaceSolution ℓ ν x = OMA.S_mo_496065.gegenbauer ℓ ν x := by
  let a : ℝ := (min x (1/2)-1)/2
  let b : ℝ := (max x (1/2)+1)/2
  have ha : -1 < a := by
    have h : (-1 : ℝ) < min x (1/2) := lt_min hx.1 (by norm_num)
    dsimp [a]; linarith
  have hb : b < 1 := by
    have h : max x (1/2) < (1 : ℝ) := max_lt hx.2 (by norm_num)
    dsimp [b]; linarith
  have hax : a < x := by dsimp [a]; have := min_le_left x (1/2); linarith [hx.1]
  have hxb : x < b := by dsimp [b]; have := le_max_left x (1/2); linarith [hx.2]
  have ha0 : a < 1/2 := by dsimp [a]; have := min_le_right x (1/2); linarith
  have h0b : 1/2 < b := by dsimp [b]; have := le_max_right x (1/2); linarith
  have hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1 := fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hsub' : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := fun t ht => hsub ⟨ht.1.le,ht.2.le⟩
  have hEq := second_order_unique_compact
    ((continuousOn_gegenbauerLinearP ℓ ν).mono hsub)
    ((continuousOn_gegenbauerLinearQ ℓ).mono hsub)
    (show (1/2 : ℝ) ∈ Ioo a b from ⟨ha0,h0b⟩)
    (fun t ht => hasDerivAt_laplaceSolution_linear_first hl hn (hsub' ht))
    (fun t ht => hasDerivAt_laplaceSolution_linear_second hl hn (hsub' ht))
    (fun t ht => hasDerivAt_gegenbauer (ν := ν) hl.le ⟨(hsub' ht).1,by linarith [(hsub' ht).2]⟩)
    (fun t ht => hasDerivAt_gegenbauer_linear_second hl.le (hsub' ht))
    (laplaceSolution_eq_gegenbauer_positive hl hn (show (1/2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num))
    (laplaceSolution_derivative_eq_positive hl hn (show (1/2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num))
  exact hEq ⟨hax,hxb⟩

lemma gegenbauer_corrected_laplace_identity {ℓ ν x : ℝ} (hl : 0 < ℓ) (hn : 2 < ν)
    (hx : x ∈ Ioo (-1 : ℝ) 0) :
    OMA.S_mo_496065.gegenbauer ℓ ν x =
      laplaceAverage (gegenbauerLaplaceMeasure ℓ) ν x-
        Real.sin (Real.pi*ν)*laplaceBranchCorrection ℓ ν x := by
  rw [← laplaceSolution_eq_gegenbauer hl hn ⟨hx.1,by linarith [hx.2]⟩]
  simp only [laplaceSolution,regularizedCorrection,if_pos hx.2]

 theorem full_gegenbauer_bound : (type_of% @OMA.S_mo_496065.main) :=
  exact_main_of_corrected_laplace_higher (fun _ hl _ hn _ hx => gegenbauer_corrected_laplace_identity hl hn hx)

end OMA.GegenbauerPreparation

theorem OMA.solution : type_of% @OMA.S_mo_496065.main :=
  OMA.GegenbauerPreparation.full_gegenbauer_bound
