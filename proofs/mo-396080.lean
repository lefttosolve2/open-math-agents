import OMAStatements.S_mo_396080
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open scoped BigOperators ComplexConjugate Topology
open Complex Filter Set Metric Real MeasureTheory
open OMA.S_mo_396080

namespace OMA.S_mo_396080

private noncomputable def q (z : ℂ) : ℂ := 1 + z / 2 + 3 * z ^ 2 / 8 + 5 * z ^ 3 / 16
private noncomputable def revQ (z : ℂ) : ℂ := 5 / 16 + 3 * z / 8 + z ^ 2 / 2 + z ^ 3
private noncomputable def eps : ℝ := 1 / 100000
private noncomputable def scale : ℝ := 1 + 2592 * eps ^ 2
private noncomputable def landau : ℝ := 381 / 256

private lemma q_analytic (z : ℂ) : AnalyticAt ℂ q z := by unfold q; fun_prop
private lemma revQ_analytic (z : ℂ) : AnalyticAt ℂ revQ z := by unfold revQ; fun_prop

private lemma fact_ne_zero (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by
  exact_mod_cast n.factorial_ne_zero

private lemma coeff_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    coeff f n = coeff g n := by simp only [coeff, h.iteratedDeriv_eq n]

private lemma coeff_zero (f : ℂ → ℂ) : coeff f 0 = f 0 := by simp [coeff]

private lemma coeff_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : coeff (fun z => f z + g z) n = coeff f n + coeff g n := by
  rw [coeff, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div, coeff, coeff]

private lemma coeff_const_mul (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    coeff (fun z => c * f z) n = c * coeff f n := by
  rw [coeff, iteratedDeriv_const_mul_field c f, coeff, mul_div_assoc]

private lemma coeff_monomial (c : ℂ) (k n : ℕ) :
    coeff (fun z => c * z ^ k) n = if n = k then c else 0 := by
  rw [coeff_const_mul, coeff, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst n
    rw [div_self (fact_ne_zero k), mul_one]
  · simp

private lemma coeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : coeff (fun z => f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), coeff f i * coeff g (n - i) := by
  rw [coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n-i).factorial : ℂ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  simp only [coeff]
  rw [div_mul_div_comm]
  apply (div_eq_div_iff (fact_ne_zero n) (mul_ne_zero (fact_ne_zero i) (fact_ne_zero (n-i)))).2
  rw [← h]
  ring

private lemma coeff_scale_arg {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disc)
    {u : ℂ} (hu : u ∈ disc) (n : ℕ) :
    coeff (fun z => f (u * z)) n = coeff f n * u ^ n := by
  have hmap : MapsTo (u * ·) disc disc := by
    intro z hz
    rw [mem_ball_zero_iff] at hu hz ⊢
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hu.le (norm_nonneg z)).trans_lt (by simpa using hz)
  have ho : IsOpen disc := isOpen_ball
  have h0 : (0 : ℂ) ∈ disc := by simp
  have hg : AnalyticAt ℂ (fun z => f (u * z)) 0 := by
    have hh := hf 0 h0
    simpa only [mul_zero] using
      (show AnalyticAt ℂ (fun z => f (u * z)) 0 by
        exact (by simpa only [mul_zero] using hh : AnalyticAt ℂ f (u * 0)).comp (by fun_prop))
  have h := iteratedDerivWithin_comp_const_smul (n := n) h0 ho.uniqueDiffOn
    (fun z hz => (hf z hz).contDiffAt.contDiffWithinAt) u hmap
  rw [mul_zero, iteratedDerivWithin_eq_iteratedDeriv ho.uniqueDiffOn hg.contDiffAt h0,
    iteratedDerivWithin_eq_iteratedDeriv ho.uniqueDiffOn (hf 0 h0).contDiffAt h0, smul_eq_mul] at h
  rw [coeff, h, mul_div_assoc, mul_comm, coeff]

private lemma coeff_circle {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (n : ℕ) : coeff f n = circleAverage (fun z => (z ^ n)⁻¹ * f z) 0 1 := by
  rw [circleAverage_eq_circleIntegral (by norm_num)]
  simp only [sub_zero, smul_eq_mul]
  have h := hf.circleIntegral_one_div_sub_center_pow_smul (by norm_num) n
  simp only [sub_zero, one_div, smul_eq_mul] at h
  have hfun (z : ℂ) : z⁻¹ * ((z ^ n)⁻¹ * f z) = ((z ^ (n + 1))⁻¹ * f z) := by
    rw [pow_succ, mul_inv, mul_left_comm, mul_assoc]
  simp_rw [hfun, h]
  have hπ : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  unfold coeff
  field_simp [hπ, fact_ne_zero]

private lemma poly4_coeff (a b c d : ℂ) (n : ℕ) :
    coeff (fun z => a * z^0 + b * z^1 + c * z^2 + d * z^3) n =
      (if n = 0 then a else 0) + (if n = 1 then b else 0) +
      (if n = 2 then c else 0) + (if n = 3 then d else 0) := by
  rw [coeff_add (by fun_prop) (by fun_prop), coeff_add (by fun_prop) (by fun_prop),
    coeff_add (by fun_prop) (by fun_prop)]
  simp only [coeff_monomial]

private lemma q_coeff (n : ℕ) : coeff q n =
    (if n = 0 then 1 else 0) + (if n = 1 then 1/2 else 0) +
    (if n = 2 then 3/8 else 0) + (if n = 3 then 5/16 else 0) := by
  convert poly4_coeff 1 (1/2) (3/8) (5/16) n using 2
  ext z
  unfold q
  ring

private lemma q_sq_coeff {n : ℕ} (hn : n ≤ 3) : coeff (fun z => q z ^ 2) n = 1 := by
  simp_rw [pow_two]
  rw [coeff_mul (q_analytic _) (q_analytic _)]
  interval_cases n <;> norm_num [Finset.sum_range_succ, q_coeff]

-- The first four coefficients of q² are one, so a single Cauchy coefficient
-- expresses the whole third partial sum.
private lemma landau_coeff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    coeff (fun z => f z * q z ^ 2) 3 = ∑ n ∈ Finset.range 4, coeff f n := by
  rw [coeff_mul hf (show AnalyticAt ℂ (fun z => q z^2) 0 from (q_analytic _).pow 2)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [q_sq_coeff (Nat.sub_le ..), mul_one]

private noncomputable def cross (z : ℂ) : ℂ := 103 * z / 64 + 17 * z ^ 2 / 16 + 5 * z ^ 3 / 8

private lemma q_norm_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖q z‖ ^ 2 = landau + (cross z).re := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [normSq_apply, pow_two, hz] using (Complex.sq_norm z).symm
  rw [Complex.sq_norm]
  unfold q landau cross
  simp only [normSq_apply, pow_succ, pow_zero, div_re, div_im, mul_re, mul_im, add_re, add_im,
    one_re, one_im, re_ofNat, im_ofNat]
  norm_num
  linear_combination ((25 * z.re^4 + 60 * z.re^3 + 50 * z.re^2 * z.im^2 + 141 * z.re^2 +
    60 * z.re * z.im^2 + 156 * z.re + 25 * z.im^4 - 19 * z.im^2 + 125) / 256) * h

private lemma q_average : circleAverage (fun z => ‖q z‖ ^ 2) 0 1 = landau := by
  have hc : Continuous cross := by unfold cross; fun_prop
  have hd : Differentiable ℂ cross := by unfold cross; fun_prop
  have hci : CircleIntegrable cross 0 1 := hc.continuousOn.circleIntegrable'
  have hmean : circleAverage cross 0 1 = 0 := by
    have h := (hd.diffContOnCl (s := ball 0 |(1 : ℝ)|)).circleAverage
    simpa [cross] using h
  rw [circleAverage_congr_sphere (f₂ := fun z => landau + (cross z).re)]
  · have hre : CircleIntegrable (fun z => (cross z).re) 0 1 :=
      (continuous_re.comp hc).continuousOn.circleIntegrable'
    rw [circleAverage_fun_add (circleIntegrable_const landau 0 1) hre, circleAverage_const]
    have hr := reCLM.circleAverage_comp_comm hci
    rw [show circleAverage (fun z => (cross z).re) 0 1 = 0 by
      simpa [Function.comp_def, hmean] using hr, add_zero]
  · intro z hz
    exact q_norm_sq (by simpa [mem_sphere_zero_iff_norm] using hz)

private lemma circle_norm_le (f : ℂ → ℂ) :
    ‖circleAverage f 0 1‖ ≤ circleAverage (fun z => ‖f z‖) 0 1 := by
  unfold circleAverage
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
    (inv_nonneg.mpr Real.two_pi_pos.le)

private lemma norm_coeff_q (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (closedBall 0 1))
    (hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1) :
    ‖coeff (fun z => g z * q z ^ 2) 3‖ ≤ landau := by
  have hq : Differentiable ℂ q := fun z => (q_analytic z).differentiableAt
  have hgd : DifferentiableOn ℂ (fun z => g z * q z ^ 2) (closedBall 0 1) :=
    hg.mul (hq.differentiableOn.pow 2)
  rw [coeff_circle hgd]
  refine (circle_norm_le _).trans ?_
  rw [← q_average]
  have hcont : ContinuousOn (fun z : ℂ => (z^3)⁻¹ * (g z * q z^2)) (sphere 0 1) := by
    apply (continuousOn_id.pow 3 |>.inv₀ ?_).mul
      (hgd.continuousOn.mono sphere_subset_closedBall)
    intro z hz
    exact pow_ne_zero _ (by simpa [mem_sphere_zero_iff_norm] using
      (show z ≠ 0 from ne_of_mem_sphere hz (by norm_num)))
  apply circleAverage_mono (hcont.norm.circleIntegrable (by norm_num))
    ((hq.continuous.norm.pow 2).continuousOn.circleIntegrable')
  intro z hz
  have hn : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
  rw [norm_mul, norm_inv, norm_pow, hn, one_pow, inv_one, one_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (hle z (sphere_subset_closedBall (by simpa using hz)))

private lemma norm₁_le : norm₁ 3 ≤ ENNReal.ofReal landau := by
  apply sSup_le
  rintro _ ⟨f, hf, u, hu, rfl⟩
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  let g : ℂ → ℂ := fun z => f (u * z)
  have hmap : MapsTo (u * ·) (closedBall (0 : ℂ) 1) disc := by
    intro z hz
    rw [mem_ball_zero_iff] at hu ⊢
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg u)).trans_lt (by simpa using hu)
  have hg : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ g z := fun z hz =>
    (hf.1 _ (hmap hz)).comp (show AnalyticAt ℂ (u * ·) z by fun_prop)
  have hb := norm_coeff_q g (fun z hz => (hg z hz).differentiableWithinAt)
    (fun z hz => hf.2 _ (hmap hz))
  rw [landau_coeff (hg 0 (by simp))] at hb
  simpa [g, trunc₁, coeff_scale_arg hf.1 hu] using hb

private lemma scale_pos : 0 < scale := by norm_num [scale, eps]
private lemma eps_pos : 0 < eps := by norm_num [eps]

private lemma q_norm_lower {z : ℂ} (hz : ‖z‖ ≤ 1) : 1/3 ≤ ‖q z‖ := by
  have hp (n : ℕ) : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  let a : ℂ := (1/8 : ℂ) * z^2
  let b : ℂ := (1/8 : ℂ) * z^3
  let c : ℂ := (5/32 : ℂ) * z^4
  have ha : ‖a‖ ≤ 1/8 := by
    dsimp [a]; rw [norm_mul]; norm_num [norm_div]; nlinarith [hp 2]
  have hb : ‖b‖ ≤ 1/8 := by
    dsimp [b]; rw [norm_mul]; norm_num [norm_div]; nlinarith [hp 3]
  have hc : ‖c‖ ≤ 5/32 := by
    dsimp [c]; rw [norm_mul]; norm_num [norm_div]; nlinarith [hp 4]
  have hs : ‖a + b - c‖ ≤ 13/32 := by
    linarith [norm_sub_le (a+b) c, norm_add_le a b]
  have he : (1 - (1/2 : ℂ) * z) * q z = 1 + (a + b - c) := by
    dsimp [q, a, b, c]
    ring
  have hu : ‖(1 : ℂ) - (1/2 : ℂ) * z‖ ≤ 3/2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    norm_num [norm_div]
    linarith
  have hl := norm_sub_norm_le (1 : ℂ) (-(a+b-c))
  rw [norm_one, norm_neg, sub_neg_eq_add, ← he, norm_mul] at hl
  nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg (q z))]

private lemma q_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : q z ≠ 0 := by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (by norm_num) (q_norm_lower hz)

-- On the torus, the reflection of q gives a function of modulus one.
-- This perturbation has a nonnegative real cross term there.
private noncomputable def p (z w : ℂ) : ℂ := 2 * z * (z^2 - w) - (z^2 - w)^2
private noncomputable def denom (z : ℂ) : ℂ := (scale : ℂ) * q z ^ 2
private noncomputable def witness (z : ℂ × ℂ) : ℂ :=
  (revQ z.1 * q z.1 - (eps : ℂ) * p z.1 z.2) / denom z.1

private lemma denom_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : denom z ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr scale_pos.ne') (pow_ne_zero _ (q_ne_zero hz))

private lemma witness_analytic {z : ℂ × ℂ} (hz : ‖z.1‖ ≤ 1) : AnalyticAt ℂ witness z := by
  have hz₁ : AnalyticAt ℂ (fun t : ℂ × ℂ => t.1) z := analyticAt_fst
  have hz₂ : AnalyticAt ℂ (fun t : ℂ × ℂ => t.2) z := analyticAt_snd
  have hq := (q_analytic z.1).comp hz₁
  have hr := (revQ_analytic z.1).comp hz₁
  have hp : AnalyticAt ℂ (fun t : ℂ × ℂ => p t.1 t.2) z := by
    unfold p
    exact (((analyticAt_const.mul hz₁).mul ((hz₁.pow 2).sub hz₂))).sub
      (((hz₁.pow 2).sub hz₂).pow 2)
  have hd : AnalyticAt ℂ (fun t : ℂ × ℂ => denom t.1) z :=
    analyticAt_const.mul (hq.pow 2)
  exact ((hr.mul hq).sub (analyticAt_const.mul hp)).div hd (denom_ne_zero hz)

private lemma unit_mul_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hz]
  norm_num

private lemma reflect_q {z : ℂ} (hz : ‖z‖ = 1) : revQ z = z^3 * conj (q z) := by
  have h1 := unit_mul_conj hz
  have h2 : z^2 * (conj z)^2 = 1 := by rw [← mul_pow, h1, one_pow]
  have h3 : z^3 * (conj z)^3 = 1 := by rw [← mul_pow, h1, one_pow]
  unfold revQ q
  simp only [map_add, map_div₀, map_mul, map_pow, map_ofNat, map_one]
  linear_combination -(z^2 / 2) * h1 - (3*z/8) * h2 - (5/16 : ℂ) * h3

private lemma p_re_nonneg {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    0 ≤ ((conj z)^3 * p z w).re := by
  have h1 := unit_mul_conj hz
  have h2 : (conj z)^2 * z^2 = 1 := by rw [← mul_pow, mul_comm, h1, one_pow]
  have ht : (conj z)^3 * (2*z*(z^2-w)) = 2 * (1 - (conj z)^2 * w) := by
    linear_combination (2 * ((conj z)^2 * z^2 - (conj z)^2 * w)) * h1 + 2 * h2
  have hs : ‖z^2 - w‖^2 = (2 * (1 - (conj z)^2 * w)).re := by
    rw [Complex.sq_norm, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_pow, hz, hw]
    have he : (z ^ 2 * conj w).re = ((conj z)^2 * w).re := by
      rw [← conj_re (z ^ 2 * conj w), map_mul, map_pow, conj_conj]
    rw [he]
    simp only [mul_re, sub_re, one_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    ring
  have hb : ((conj z)^3 * (z^2-w)^2).re ≤ ‖z^2-w‖^2 := by
    convert re_le_norm ((conj z)^3 * (z^2-w)^2) using 1
    simp [norm_pow, hz]
  rw [p, mul_sub, ht, sub_re, ← hs]
  linarith

private lemma p_norm_le {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : ‖p z w‖ ≤ 8 := by
  have hu : ‖z^2-w‖ ≤ 2 := by
    calc
      ‖z^2-w‖ ≤ ‖z^2‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, hw]; norm_num
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, hz]
  norm_num
  nlinarith [sq_nonneg (‖z^2-w‖ - 2), mul_nonneg (norm_nonneg (z^2-w)) (sub_nonneg.mpr hu)]

private lemma witness_on_torus {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖witness (z,w)‖ ≤ 1 := by
  have hq := q_norm_lower hz.le
  have hqpos := norm_pos_iff.mpr (q_ne_zero hz.le)
  have hr : revQ z * q z = z^3 * (normSq (q z) : ℂ) := by
    rw [reflect_q hz, mul_assoc, ← normSq_eq_conj_mul_self]
  have hcross : 0 ≤ ((revQ z * q z) * conj ((eps : ℂ) * p z w)).re := by
    have hEq : ((revQ z * q z) * conj ((eps : ℂ) * p z w)).re =
        (normSq (q z) * eps) * ((conj z)^3 * p z w).re := by
      rw [← conj_re ((revQ z * q z) * conj ((eps : ℂ) * p z w)), hr]
      simp only [map_mul, map_pow, conj_ofReal, conj_conj]
      rw [show (conj z)^3 * (normSq (q z) : ℂ) * ((eps : ℂ) * p z w) =
          ((normSq (q z) * eps : ℝ) : ℂ) * ((conj z)^3 * p z w) by push_cast; ring,
        mul_re]
      simp
    rw [hEq]
    exact mul_nonneg (mul_nonneg (normSq_nonneg _) eps_pos.le) (p_re_nonneg hz hw)
  have hnum : ‖revQ z * q z - (eps : ℂ) * p z w‖^2 ≤ ‖q z‖^4 + 64 * eps^2 := by
    have hA : normSq (revQ z * q z) = ‖q z‖^4 := by
      rw [hr, normSq_mul, map_pow, normSq_eq_norm_sq z, hz, normSq_ofReal,
        normSq_eq_norm_sq (q z)]
      ring
    have hB : normSq ((eps : ℂ) * p z w) = eps^2 * ‖p z w‖^2 := by
      rw [normSq_mul, normSq_ofReal, normSq_eq_norm_sq]
      ring
    rw [Complex.sq_norm, normSq_sub, hA, hB]
    have hp2 : ‖p z w‖ ^ 2 ≤ 64 := by nlinarith [p_norm_le hz hw, norm_nonneg (p z w)]
    nlinarith [mul_nonneg (sq_nonneg eps) (sub_nonneg.mpr hp2)]
  have hden : ‖denom z‖ = scale * ‖q z‖^2 := by
    simp [denom, norm_pow, abs_of_pos scale_pos]
  have hpow : (1/81 : ℝ) ≤ ‖q z‖^4 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/3 : ℝ)) hq (4 : ℕ)
    norm_num at h ⊢
    exact h
  have hcompare : ‖q z‖^4 + 64 * eps^2 ≤ (scale * ‖q z‖^2)^2 := by
    unfold scale
    nlinarith [mul_nonneg (sq_nonneg eps) (sub_nonneg.mpr hpow),
      mul_nonneg (sq_nonneg (2592 * eps ^ 2)) (show 0 ≤ ‖q z‖^4 by positivity)]
  simp only [witness, norm_div, hden]
  rw [div_le_one (mul_pos scale_pos (sq_pos_of_pos hqpos))]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg scale_pos.le (sq_nonneg _))).mp
    (hnum.trans hcompare)

private lemma max_disc {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ 1 := by
  apply norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    (hf.mono closure_ball_subset_closedBall).diffContOnCl
  · intro u hu
    rw [frontier_ball _ (by norm_num)] at hu
    exact h u (by simpa [mem_sphere_zero_iff_norm] using hu)
  · rw [closure_ball _ (by norm_num)]
    exact mem_closedBall_zero_iff.mpr hz

private lemma witness_unit : UnitBall₂ witness := by
  constructor
  · intro z hz
    exact witness_analytic (mem_ball_zero_iff.mp hz.1).le
  · rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hzn := (mem_ball_zero_iff.mp hz).le
    have hwn := (mem_ball_zero_iff.mp hw).le
    have hd₁ (w : ℂ) : DifferentiableOn ℂ (fun z : ℂ => witness (z,w)) (closedBall 0 1) := by
      intro u hu
      have hf : AnalyticAt ℂ (fun v : ℂ => (v,w)) u := analyticAt_id.prod analyticAt_const
      exact (AnalyticAt.comp (f := fun v : ℂ => (v,w)) (x := u)
        (witness_analytic (mem_closedBall_zero_iff.mp hu)) hf).differentiableWithinAt
    have hd₂ (z : ℂ) (hz : ‖z‖ ≤ 1) : DifferentiableOn ℂ (fun w : ℂ => witness (z,w))
        (closedBall 0 1) := by
      intro u hu
      have hf : AnalyticAt ℂ (fun v : ℂ => (z,v)) u := analyticAt_const.prod analyticAt_id
      exact (AnalyticAt.comp (f := fun v : ℂ => (z,v)) (x := u)
        (witness_analytic hz) hf).differentiableWithinAt
    exact max_disc (hd₁ w) (fun u hu => max_disc (hd₂ u hu.le)
      (fun v hv => witness_on_torus hu hv) hwn) hzn

private lemma revQ_coeff (n : ℕ) : coeff revQ n =
    (if n = 0 then 5/16 else 0) + (if n = 1 then 3/8 else 0) +
      (if n = 2 then 1/2 else 0) + (if n = 3 then 1 else 0) := by
  convert poly4_coeff (5/16) (3/8) (1/2) 1 n using 2
  ext z
  unfold revQ
  ring

private lemma coeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : coeff (fun z => f z - g z) n = coeff f n - coeff g n := by
  rw [coeff, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div, coeff, coeff]

private noncomputable def num₀ (z : ℂ) : ℂ :=
  revQ z * q z - (eps : ℂ) * (2*z^3 - z^4)
private noncomputable def num₁ (z : ℂ) : ℂ := (eps : ℂ) * (2*z - 2*z^2)
private noncomputable def num₂ (_ : ℂ) : ℂ := eps
private noncomputable def part₀ (z : ℂ) : ℂ := num₀ z / denom z
private noncomputable def part₁ (z : ℂ) : ℂ := num₁ z / denom z
private noncomputable def part₂ (z : ℂ) : ℂ := num₂ z / denom z

private lemma witness_parts (z : ℂ) : (fun w => witness (z,w)) =
    fun w => part₀ z * w^0 + part₁ z * w^1 + part₂ z * w^2 + 0 * w^3 := by
  funext w
  unfold witness p part₀ part₁ part₂ num₀ num₁ num₂
  simp only [pow_zero, mul_one, pow_one, zero_mul, add_zero, div_eq_mul_inv]
  ring

private lemma witness_coeff (n m : ℕ) : coeff₂ witness n m = coeff
    (fun z => (if m = 0 then part₀ z else 0) + (if m = 1 then part₁ z else 0) +
      (if m = 2 then part₂ z else 0) + (if m = 3 then 0 else 0)) n := by
  unfold coeff₂
  congr 1
  funext z
  rw [witness_parts, poly4_coeff]

private lemma scaled_sum (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) {n : ℕ} (hn : n ≤ 3) :
    coeff (fun z => denom z * f z) n = (scale : ℂ) * ∑ i ∈ Finset.range (n+1), coeff f i := by
  have he : (fun z => denom z * f z) = (fun z => (scale : ℂ) * (f z * q z^2)) := by
    funext z
    unfold denom
    ring
  rw [he, coeff_const_mul (fun z => f z * q z^2), coeff_mul hf (show AnalyticAt ℂ (fun z => q z^2) 0 from (q_analytic _).pow 2)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [q_sq_coeff ((Nat.sub_le ..).trans hn), mul_one]

private lemma part_sum {num : ℂ → ℂ} (hnum : AnalyticAt ℂ num 0) {n : ℕ} (hn : n ≤ 3) :
    ∑ i ∈ Finset.range (n+1), coeff (fun z => num z / denom z) i = coeff num n / (scale : ℂ) := by
  have hd : AnalyticAt ℂ denom 0 := analyticAt_const.mul ((q_analytic _).pow 2)
  have hp : AnalyticAt ℂ (fun z => num z / denom z) 0 := hnum.div hd (denom_ne_zero (by simp))
  rw [eq_div_iff (ofReal_ne_zero.mpr scale_pos.ne'), mul_comm, ← scaled_sum _ hp hn]
  apply coeff_congr
  have hover : ∀ᶠ z : ℂ in 𝓝 0, z ∈ disc := isOpen_ball.mem_nhds (by simp)
  filter_upwards [hover] with z hz
  exact mul_div_cancel₀ _ (denom_ne_zero (mem_ball_zero_iff.mp hz).le)

private lemma coeff_num₀ : coeff num₀ 3 = (landau : ℂ) - 2 * (eps : ℂ) := by
  have hp : (fun z : ℂ => 2*z^3-z^4) = (fun z => (2 : ℂ) * z^3 - 1*z^4) := by
    funext z; ring
  unfold num₀
  have ha : AnalyticAt ℂ (fun z => revQ z * q z) 0 := (revQ_analytic _).mul (q_analytic _)
  rw [coeff_sub ha (by fun_prop), coeff_mul (revQ_analytic _) (q_analytic _),
    coeff_const_mul (fun z => 2*z^3-z^4), hp, coeff_sub (by fun_prop) (by fun_prop),
    coeff_monomial, coeff_monomial]
  norm_num [Finset.sum_range_succ, q_coeff, revQ_coeff, landau, eps]

private lemma coeff_num₁ : coeff num₁ 1 = 2 * (eps : ℂ) := by
  have h : (fun z : ℂ => 2*z-2*z^2) = (fun z => (2 : ℂ) * z^1 - 2*z^2) := by
    funext z; ring
  unfold num₁
  rw [coeff_const_mul (fun z => 2*z-2*z^2), h, coeff_sub (by fun_prop) (by fun_prop)]
  rw [coeff_monomial, coeff_monomial, if_pos rfl, if_neg (by decide : (1 : ℕ) ≠ 2), sub_zero]
  ring

private lemma triangle_indices :
    ((Finset.range 4 ×ˢ Finset.range 4).filter
      (fun nm : ℕ × ℕ => (1 : ℝ) * nm.1 + (3/2 : ℝ) * nm.2 ≤ 3)) =
      {(0,0), (1,0), (2,0), (3,0), (0,1), (1,1), (0,2)} := by
  classical
  ext ⟨n,m⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  by_cases hn : n < 4 <;> by_cases hm : m < 4
  · interval_cases n <;> interval_cases m <;> norm_num
  all_goals omega

-- The retained w² term contributes eps, while the contributions linear in w
-- cancel the eps term from the slice w = 0.
private lemma trunc_at_corner :
    trunc₂ 1 (3/2) 3 witness (1,1) = (((landau + eps) / scale : ℝ) : ℂ) := by
  have h0 := part_sum (num := num₀)
    ((revQ_analytic _).mul (q_analytic _) |>.sub (by unfold eps; fun_prop)) (n := 3) (by omega)
  have h1 := part_sum (num := num₁) (by unfold num₁; fun_prop) (n := 1) (by omega)
  have h2 := part_sum (num := num₂) (by unfold num₂; fun_prop) (n := 0) (by omega)
  rw [coeff_num₀] at h0
  rw [coeff_num₁] at h1
  rw [coeff_zero] at h2
  change (∑ i ∈ Finset.range 4, coeff part₀ i) = _ at h0
  change (∑ i ∈ Finset.range 2, coeff part₁ i) = _ at h1
  change (∑ i ∈ Finset.range 1, coeff part₂ i) = (eps : ℂ) / (scale : ℂ) at h2
  have hsum : trunc₂ 1 (3/2) 3 witness (1,1) =
      (∑ i ∈ Finset.range 4, coeff part₀ i) + (∑ i ∈ Finset.range 2, coeff part₁ i) +
      (∑ i ∈ Finset.range 1, coeff part₂ i) := by
    classical
    simp only [trunc₂, one_pow, mul_one]
    rw [show ⌊(3 : ℝ)⌋₊ + 1 = 4 by norm_num, triangle_indices]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_range_succ, witness_coeff]
    ring
  rw [hsum, h0, h1, h2]
  push_cast
  ring

private lemma witness_beats : ∃ z ∈ bidisc, landau < ‖trunc₂ 1 (3/2) 3 witness z‖ := by
  let G : ℂ → ℝ := fun z => ‖trunc₂ 1 (3/2) 3 witness (z,z)‖
  have hG : Continuous G := by
    unfold G trunc₂
    apply Continuous.norm
    apply continuous_finsetSum
    intro i hi
    fun_prop
  by_contra! h
  have hh : disc ⊆ {z | G z ≤ landau} := fun z hz => h (z,z) ⟨hz,hz⟩
  have hn : (1 : ℂ) ∈ closure disc := by
    rw [show disc = ball (0 : ℂ) 1 from rfl, closure_ball _ (by norm_num)]
    simp
  have hc := closure_minimal hh (isClosed_le hG continuous_const) hn
  change ‖trunc₂ 1 (3/2) 3 witness (1,1)‖ ≤ landau at hc
  rw [trunc_at_corner, norm_real, Real.norm_eq_abs] at hc
  norm_num [landau, eps, scale] at hc

end OMA.S_mo_396080

open OMA.S_mo_396080 in
theorem OMA.solution : type_of% @OMA.S_mo_396080.main := by
  refine ⟨1, 3/2, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  obtain ⟨z, hz, hlt⟩ := witness_beats
  have hlo : ‖trunc₂ 1 (3/2) 3 witness z‖ₑ ≤ norm₂ 1 (3/2) 3 :=
    le_sSup ⟨witness, witness_unit, z, hz, rfl⟩
  refine lt_of_le_of_lt norm₁_le (lt_of_lt_of_le ?_ hlo)
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff ((by norm_num [landau] : 0 < landau).trans hlt)]
  exact hlt
