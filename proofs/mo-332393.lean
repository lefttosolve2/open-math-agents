import OMAStatements.S_mo_332393
import Mathlib


open MeasureTheory Set OMA.S_mo_332393
open scoped ENNReal

namespace Aux332393

lemma density_measurable :
    Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)) := by
  fun_prop

lemma integral_standardCN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) :
    (∫ z, g z ∂standardCN) = ∫ z, (Real.exp (-‖z‖ ^ 2) / Real.pi) • g z := by
  unfold standardCN
  rw [integral_withDensity_eq_integral_toReal_smul density_measurable]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le Real.pi_nonneg)]
  · exact Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top

lemma vol_exp {b : ℝ} (hb : 0 < b) :
    (∫ z : ℂ, Real.exp (-(b * ‖z‖ ^ 2))) = Real.pi * b⁻¹ := by
  have h := Complex.integral_exp_neg_mul_rpow (p := 2) (b := b) (by norm_num) hb
  norm_num [neg_mul, Real.Gamma_two] at h ⊢
  simpa [Real.rpow_neg_one] using h

lemma vol_sq_exp {b : ℝ} (hb : 0 < b) :
    (∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-(b * ‖z‖ ^ 2))) = Real.pi * (b⁻¹) ^ 2 := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := b)
    (by norm_num) (by norm_num) hb
  simpa [neg_mul] using h

lemma density_mul_exp (a : ℝ) (z : ℂ) :
    Real.exp (-‖z‖ ^ 2) / Real.pi * Real.exp (-(a * ‖z‖ ^ 2)) =
      Real.pi⁻¹ * Real.exp (-((1 + a) * ‖z‖ ^ 2)) := by
  have h : Real.exp (-‖z‖ ^ 2) * Real.exp (-(a * ‖z‖ ^ 2)) =
      Real.exp (-((1 + a) * ‖z‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-‖z‖ ^ 2) / Real.pi * Real.exp (-(a * ‖z‖ ^ 2))
      = Real.pi⁻¹ * (Real.exp (-‖z‖ ^ 2) * Real.exp (-(a * ‖z‖ ^ 2))) := by ring
    _ = Real.pi⁻¹ * Real.exp (-((1 + a) * ‖z‖ ^ 2)) := by rw [h]

lemma std_exp {a : ℝ} (ha : 0 ≤ a) :
    (∫ z, Real.exp (-(a * ‖z‖ ^ 2)) ∂standardCN) = (1 + a)⁻¹ := by
  rw [integral_standardCN]
  have h : (∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) / Real.pi) • Real.exp (-(a * ‖z‖ ^ 2))) =
      ∫ z : ℂ, Real.pi⁻¹ * Real.exp (-((1 + a) * ‖z‖ ^ 2)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [smul_eq_mul, density_mul_exp]
  rw [h, integral_const_mul, vol_exp (by linarith), ← mul_assoc,
    inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

lemma std_sq_exp {a : ℝ} (ha : 0 ≤ a) :
    (∫ z, ‖z‖ ^ 2 * Real.exp (-(a * ‖z‖ ^ 2)) ∂standardCN) = ((1 + a)⁻¹) ^ 2 := by
  rw [integral_standardCN]
  have h : (∫ z : ℂ, (Real.exp (-‖z‖ ^ 2) / Real.pi) • (‖z‖ ^ 2 * Real.exp (-(a * ‖z‖ ^ 2)))) =
      ∫ z : ℂ, Real.pi⁻¹ * (‖z‖ ^ 2 * Real.exp (-((1 + a) * ‖z‖ ^ 2))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [smul_eq_mul]
    have hd := density_mul_exp a z
    linear_combination ‖z‖ ^ 2 * hd
  rw [h, integral_const_mul, vol_sq_exp (by linarith), ← mul_assoc,
    inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

lemma std_id_mul_exp (a : ℝ) :
    (∫ z, z * (Real.exp (-(a * ‖z‖ ^ 2)) : ℂ) ∂standardCN) = 0 := by
  rw [integral_standardCN]
  have h := integral_neg_eq_self
    (fun z : ℂ => (Real.exp (-‖z‖ ^ 2) / Real.pi) • (z * (Real.exp (-(a * ‖z‖ ^ 2)) : ℂ))) volume
  simp only [norm_neg, neg_mul, smul_neg, integral_neg] at h
  linear_combination -h / 2

instance : IsFiniteMeasure standardCN := by
  have h := std_exp (a := 0) le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, add_zero, inv_one] at h
  have hi : Integrable (fun _ : ℂ => (1 : ℝ)) standardCN :=
    Integrable.of_integral_ne_zero (by rw [h]; norm_num)
  exact (integrable_const_iff.mp hi).resolve_left (by norm_num)

lemma integrable_sq_standardCN :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) standardCN := by
  have h := std_sq_exp (a := 0) le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero, inv_one, one_pow] at h
  exact Integrable.of_integral_ne_zero (by rw [h]; norm_num)

noncomputable def quad {n : ℕ} (lam : Fin n → ℝ) (z : Fin n → ℂ) : ℝ :=
  ∑ k, lam k * ‖z k‖ ^ 2

lemma quad_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) (z : Fin n → ℂ) :
    0 ≤ quad lam z :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hlam k) (by positivity)

lemma star_mul_self_complex (w : ℂ) : star w * w = (‖w‖ ^ 2 : ℝ) := by
  simp [Complex.conj_mul']

lemma self_mul_star_complex (w : ℂ) : w * star w = (‖w‖ ^ 2 : ℝ) := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma entry_diagonal {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) (z : Fin n → ℂ) :
    entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j z =
      z i * star (z j) / ((1 + quad lam z : ℝ) : ℂ) := by
  unfold entry quad
  congr 1
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsum : (∑ l, Matrix.diagonal (fun k => (lam k : ℂ)) k l * z l) = (lam k : ℂ) * z k := by
    simp [Matrix.diagonal]
  rw [hsum]
  have h := star_mul_self_complex (z k)
  calc star (z k) * ((lam k : ℂ) * z k)
      = (lam k : ℂ) * (star (z k) * z k) := by ring
    _ = (lam k : ℂ) * ((‖z k‖ : ℝ) : ℂ) ^ 2 := by rw [h]; push_cast; ring

lemma measurable_quad {n : ℕ} (lam : Fin n → ℝ) : Measurable (quad lam) := by
  unfold quad
  fun_prop

lemma integrable_sq_add {n : ℕ} (i j : Fin n) :
    Integrable (fun z : Fin n → ℂ => ‖z i‖ ^ 2 + ‖z j‖ ^ 2) (vectorCN n) := by
  unfold vectorCN
  exact (integrable_comp_eval (μ := fun _ : Fin n => standardCN) (i := i)
      (f := fun w : ℂ => ‖w‖ ^ 2) integrable_sq_standardCN).add
    (integrable_comp_eval (μ := fun _ : Fin n => standardCN) (i := j)
      (f := fun w : ℂ => ‖w‖ ^ 2) integrable_sq_standardCN)

lemma norm_num_le {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    ‖z i * star (z j)‖ ≤ ‖z i‖ ^ 2 + ‖z j‖ ^ 2 := by
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖z i‖ - ‖z j‖),
    mul_nonneg (norm_nonneg (z i)) (norm_nonneg (z j))]

noncomputable def lap {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) (z : Fin n → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-(t * (1 + quad lam z))) : ℂ) * (z i * star (z j))

noncomputable def factor {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) (t : ℝ) (k : Fin n) (w : ℂ) : ℂ :=
  (if k = i then w else 1) * (if k = j then star w else 1) *
    (Real.exp (-(t * lam k * ‖w‖ ^ 2)) : ℂ)

lemma measurable_lap {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    Measurable (Function.uncurry (lap lam i j)) := by
  have hq := measurable_quad lam
  unfold lap Function.uncurry
  fun_prop

lemma norm_lap_le {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n)
    (z : Fin n → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖lap lam i j z t‖ ≤ (‖z i‖ ^ 2 + ‖z j‖ ^ 2) * Real.exp (-t) := by
  have hq : 0 ≤ quad lam z := quad_nonneg hlam z
  have hexp : Real.exp (-(t * (1 + quad lam z))) ≤ Real.exp (-t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ht.le hq]
  unfold lap
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(t * (1 + quad lam z))) * ‖z i * star (z j)‖
      ≤ Real.exp (-t) * (‖z i‖ ^ 2 + ‖z j‖ ^ 2) :=
        mul_le_mul hexp (norm_num_le i j z) (norm_nonneg _) (Real.exp_pos _).le
    _ = (‖z i‖ ^ 2 + ‖z j‖ ^ 2) * Real.exp (-t) := by ring

lemma exp_quad_split {n : ℕ} (lam : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) :
    Real.exp (-(t * (1 + quad lam z))) =
      Real.exp (-t) * ∏ k, Real.exp (-(t * lam k * ‖z k‖ ^ 2)) := by
  have hsum : (∑ k, -(t * lam k * ‖z k‖ ^ 2)) = -(t * quad lam z) := by
    unfold quad
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h : -(t * (1 + quad lam z)) = -t + ∑ k, -(t * lam k * ‖z k‖ ^ 2) := by
    rw [hsum]
    ring
  rw [h, Real.exp_add, Real.exp_sum]

lemma prod_factor {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) (z : Fin n → ℂ) (t : ℝ) :
    (∏ k, factor lam i j t k (z k)) =
      (z i * star (z j)) * ∏ k, (Real.exp (-(t * lam k * ‖z k‖ ^ 2)) : ℂ) := by
  unfold factor
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

lemma lap_eq {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) (z : Fin n → ℂ) (t : ℝ) :
    lap lam i j z t =
      (Real.exp (-t) : ℂ) * ∏ k, factor lam i j t k (z k) := by
  unfold lap
  rw [exp_quad_split, prod_factor]
  push_cast
  ring

lemma integral_lap_z {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n)
    {t : ℝ} (ht : 0 < t) :
    (∫ z, lap lam i j z t ∂vectorCN n) =
      if i = j then
        ((Real.exp (-t) * ((1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹) : ℝ) : ℂ)
      else 0 := by
  have hprod : (∫ z, lap lam i j z t ∂vectorCN n) =
      (Real.exp (-t) : ℂ) * ∏ k, ∫ w, factor lam i j t k w ∂standardCN := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun z => lap_eq lam i j z t),
      integral_const_mul]
    unfold vectorCN
    rw [integral_fintype_prod_eq_prod]
  by_cases hij : i = j
  · subst hij
    rw [hprod, if_pos rfl]
    have hk : ∀ k, (∫ w, factor lam i i t k w ∂standardCN) =
        (((1 + t * lam k)⁻¹ * (if k = i then (1 + t * lam i)⁻¹ else 1) : ℝ) : ℂ) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have hfun : (fun w => factor lam k k t k w) =
            fun w => ((‖w‖ ^ 2 * Real.exp (-(t * lam k * ‖w‖ ^ 2)) : ℝ) : ℂ) := by
          funext w
          simp only [factor, if_true]
          rw [self_mul_star_complex]
          push_cast
          ring
        rw [hfun, integral_complex_ofReal, std_sq_exp (mul_nonneg ht.le (hlam k))]
        simp [pow_two]
      · have hfun : (fun w => factor lam i i t k w) =
            fun w => ((Real.exp (-(t * lam k * ‖w‖ ^ 2)) : ℝ) : ℂ) := by
          funext w
          simp [factor, hki]
        rw [hfun, integral_complex_ofReal, std_exp (mul_nonneg ht.le (hlam k))]
        simp [hki]
    have hreal : (∏ k, (1 + t * lam k)⁻¹ * (if k = i then (1 + t * lam i)⁻¹ else 1)) =
        (1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹ := by
      rw [Finset.prod_mul_distrib]
      simp [mul_comm]
    simp_rw [hk]
    rw [← Complex.ofReal_prod, hreal]
    push_cast
    ring
  · rw [hprod, if_neg hij]
    have hi0 : (∫ w, factor lam i j t i w ∂standardCN) = 0 := by
      have hfun : (fun w => factor lam i j t i w) =
          fun w => w * (Real.exp (-(t * lam i * ‖w‖ ^ 2)) : ℂ) := by
        funext w
        simp [factor, hij]
      rw [hfun]
      exact std_id_mul_exp (t * lam i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0, mul_zero]

lemma integral_lap_t {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n)
    (z : Fin n → ℂ) :
    (∫ t in Ioi 0, lap lam i j z t) =
      entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j z := by
  have hq : 0 ≤ quad lam z := quad_nonneg hlam z
  have hD : (0 : ℝ) < 1 + quad lam z := by linarith
  have hfun : (fun t => lap lam i j z t) =
      fun t => ((Real.exp ((-(1 + quad lam z)) * t) : ℝ) : ℂ) * (z i * star (z j)) := by
    funext t
    unfold lap
    congr 2
    ring
  rw [hfun, integral_mul_const, integral_complex_ofReal,
    integral_exp_mul_Ioi (by linarith : -(1 + quad lam z) < 0) 0, entry_diagonal]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  push_cast
  rw [div_eq_mul_inv]
  ring

instance {n : ℕ} : IsFiniteMeasure (vectorCN n) := by
  unfold vectorCN
  infer_instance

lemma integrable_lap {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n) :
    Integrable (Function.uncurry (lap lam i j))
      ((vectorCN n).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hae : ∀ᵐ p ∂(vectorCN n).prod (volume.restrict (Ioi (0 : ℝ))), 0 < p.2 := by
    have hmeas : (vectorCN n).prod (volume.restrict (Ioi (0 : ℝ))) =
        ((vectorCN n).prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
      conv_lhs => rw [← Measure.restrict_univ (μ := vectorCN n)]
      rw [Measure.prod_restrict]
    rw [hmeas]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    exact hp.2
  refine Integrable.mono' ((integrable_sq_add i j).mul_prod (integrableOn_exp_neg_Ioi 0))
    (measurable_lap lam i j).aestronglyMeasurable ?_
  filter_upwards [hae] with p hp
  exact norm_lap_le hlam i j p.1 hp

lemma diagonal_part {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n) :
    Integrable (entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j) (vectorCN n) ∧
      (∫ z, entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j z ∂vectorCN n) =
        if i = j then
          ((∫ t in Ioi 0, Real.exp (-t) * ((1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹) : ℝ) : ℂ)
        else 0 := by
  have hj := integrable_lap hlam i j
  constructor
  · refine hj.integral_prod_left.congr ?_
    refine Filter.Eventually.of_forall fun z => ?_
    exact integral_lap_t hlam i j z
  · calc (∫ z, entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j z ∂vectorCN n)
        = ∫ z, (∫ t in Ioi 0, lap lam i j z t) ∂vectorCN n :=
          integral_congr_ae (Filter.Eventually.of_forall fun z =>
            (integral_lap_t hlam i j z).symm)
      _ = ∫ t in Ioi 0, ∫ z, lap lam i j z t ∂vectorCN n := integral_integral_swap hj
      _ = ∫ t in Ioi 0, (if i = j then
            ((Real.exp (-t) * ((1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹) : ℝ) : ℂ)
            else 0) :=
          setIntegral_congr_fun measurableSet_Ioi (fun t ht => integral_lap_z hlam i j ht)
      _ = if i = j then
            ((∫ t in Ioi 0, Real.exp (-t) * ((1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹) : ℝ) : ℂ)
            else 0 := by
          split_ifs with hij
          · rw [integral_complex_ofReal]
          · simp

lemma lintegral_inv_sub_top :
    (∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (r - 1)⁻¹) = ∞ := by
  have hnot : ¬ IntegrableOn (fun r : ℝ => (r - 1)⁻¹) (Ioo 1 2) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegrable_sub_inv_iff]
    norm_num
  by_contra hne
  apply hnot
  unfold IntegrableOn
  rw [← lintegral_ofReal_ne_top_iff_integrable]
  · exact hne
  · exact (by fun_prop : Measurable (fun r : ℝ => (r - 1)⁻¹)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact inv_nonneg.mpr (by linarith [hr.1])

lemma bad_bound_real {r : ℝ} (h1 : 1 < r) (h2 : r < 2) :
    Real.exp (-4) / (3 * Real.pi) * (r - 1)⁻¹ ≤
      r * (Real.exp (-r ^ 2) / Real.pi) * (r ^ 2 / (r ^ 2 - 1)) := by
  have hE : Real.exp (-4) ≤ Real.exp (-r ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hrad : (1 / 3 : ℝ) * (r - 1)⁻¹ ≤ r * (r ^ 2 / (r ^ 2 - 1)) := by
    have hr1 : r - 1 ≠ 0 := by linarith
    have hr21 : r ^ 2 - 1 ≠ 0 := by nlinarith
    have e1 : (1 / 3 : ℝ) * (r - 1)⁻¹ = 1 / (3 * (r - 1)) := by field_simp
    have e2 : r * (r ^ 2 / (r ^ 2 - 1)) = r ^ 3 / (r ^ 2 - 1) := by
      field_simp
    rw [e1, e2, div_le_div_iff₀ (by linarith) (by nlinarith)]
    have h : r + 1 ≤ 3 * r ^ 3 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith)
        (show (0 : ℝ) ≤ r ^ 2 + r + 1 by nlinarith [sq_nonneg r])]
    nlinarith [mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ r - 1 by linarith)]
  calc Real.exp (-4) / (3 * Real.pi) * (r - 1)⁻¹
      = (Real.exp (-4) / Real.pi) * ((1 / 3) * (r - 1)⁻¹) := by ring
    _ ≤ (Real.exp (-r ^ 2) / Real.pi) * (r * (r ^ 2 / (r ^ 2 - 1))) := by
        refine mul_le_mul ?_ hrad ?_ ?_
        · exact div_le_div_of_nonneg_right hE Real.pi_pos.le
        · positivity
        · exact div_nonneg (Real.exp_pos _).le Real.pi_nonneg
    _ = r * (Real.exp (-r ^ 2) / Real.pi) * (r ^ 2 / (r ^ 2 - 1)) := by ring

lemma lintegral_lower_top :
    (∫⁻ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (Real.exp (-4) / (3 * Real.pi)) * ENNReal.ofReal (p.1 - 1)⁻¹) = ∞ := by
  have hC : ENNReal.ofReal (Real.exp (-4) / (3 * Real.pi)) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    positivity
  have hmeas : Measurable (fun r : ℝ => ENNReal.ofReal (r - 1)⁻¹) := by fun_prop
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hprod := lintegral_prod_mul (μ := volume.restrict (Ioo (1 : ℝ) 2))
    (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
    (f := fun r => ENNReal.ofReal (Real.exp (-4) / (3 * Real.pi)) *
      ENNReal.ofReal (r - 1)⁻¹)
    (g := fun _ : ℝ => (1 : ℝ≥0∞)) (by fun_prop) (by fun_prop)
  simp only [mul_one] at hprod
  rw [hprod, lintegral_const_mul _ hmeas, lintegral_inv_sub_top]
  simp only [hC, ENNReal.mul_top, ne_eq, not_false_eq_true, lintegral_one,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add]
  exact ENNReal.top_mul (by rw [ENNReal.ofReal_ne_zero_iff]; linarith [Real.pi_pos])

noncomputable def bad (w : ℂ) : ℂ := ((‖w‖ ^ 2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ)

lemma bad_polar_bound {p : ℝ × ℝ} (h1 : 1 < p.1) (h2 : p.1 < 2) :
    ENNReal.ofReal (Real.exp (-4) / (3 * Real.pi)) * ENNReal.ofReal (p.1 - 1)⁻¹ ≤
      ENNReal.ofReal p.1 • (ENNReal.ofReal
        (Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) / Real.pi) *
        ‖bad (Complex.polarCoord.symm p)‖ₑ) := by
  have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos (by linarith)]
  have hbad : ‖bad (Complex.polarCoord.symm p)‖ₑ =
      ENNReal.ofReal (p.1 ^ 2 / (p.1 ^ 2 - 1)) := by
    unfold bad
    rw [← ofReal_norm, hn]
    congr 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    have he : p.1 ^ 2 / (1 - p.1 ^ 2) = -(p.1 ^ 2 / (p.1 ^ 2 - 1)) := by
      rw [show (1 : ℝ) - p.1 ^ 2 = -(p.1 ^ 2 - 1) by ring, div_neg]
    rw [he, abs_neg, abs_of_nonneg (div_nonneg (by positivity) (by nlinarith))]
  rw [hn, hbad, smul_eq_mul,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le
      (mul_nonneg (by norm_num) Real.pi_nonneg)),
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le Real.pi_nonneg),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ p.1 by linarith)]
  apply ENNReal.ofReal_le_ofReal
  have h := bad_bound_real h1 h2
  convert h using 1
  ring

lemma measurable_bad : Measurable bad := by
  unfold bad
  fun_prop

lemma lintegral_bad_top : (∫⁻ w, ‖bad w‖ₑ ∂standardCN) = ∞ := by
  have hdens : (∫⁻ w, ‖bad w‖ₑ ∂standardCN) =
      ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi) * ‖bad w‖ₑ := by
    unfold standardCN
    rw [lintegral_withDensity_eq_lintegral_mul₀ density_measurable.aemeasurable
      measurable_bad.enorm.aemeasurable]
    rfl
  apply le_antisymm le_top
  rw [← lintegral_lower_top, hdens]
  calc (∫⁻ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-4) / (3 * Real.pi)) * ENNReal.ofReal (p.1 - 1)⁻¹)
      ≤ ∫⁻ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • (ENNReal.ofReal
            (Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) / Real.pi) *
            ‖bad (Complex.polarCoord.symm p)‖ₑ) :=
        setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo)
          (fun p hp => bad_polar_bound hp.1.1 hp.1.2)
    _ ≤ ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • (ENNReal.ofReal
            (Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) / Real.pi) *
            ‖bad (Complex.polarCoord.symm p)‖ₑ) := by
        apply lintegral_mono_set
        rw [polarCoord_target]
        intro p hp
        exact ⟨mem_Ioi.mpr (by linarith [hp.1.1]), hp.2⟩
    _ = ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi) * ‖bad w‖ₑ :=
        Complex.lintegral_comp_polarCoord_symm
          (fun w : ℂ => ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi) * ‖bad w‖ₑ)

lemma not_integrable_bad : ¬ Integrable bad standardCN := by
  intro h
  have hfin := h.2
  rw [hasFiniteIntegral_iff_enorm, lintegral_bad_top] at hfin
  exact lt_irrefl _ hfin

lemma entry_one_bad (w : ℂ) :
    entry (Matrix.diagonal (fun _ : Fin 1 => ((-1 : ℝ) : ℂ))) 0 0 (fun _ => w) = bad w := by
  rw [entry_diagonal (fun _ : Fin 1 => (-1 : ℝ)) 0 0 (fun _ => w)]
  unfold bad quad
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ring_nf

lemma not_forall_integrable :
    ¬ ∀ (n : ℕ) (_ : 0 < n) (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      Integrable (entry Q i j) (vectorCN n) := by
  intro h
  have hentry := h 1 (by norm_num)
    (Matrix.diagonal (fun _ : Fin 1 => ((-1 : ℝ) : ℂ))) 0 0
  apply not_integrable_bad
  have hmp := measurePreserving_piUnique (fun _ : Fin 1 => standardCN)
  have hsymm := hmp.symm (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℂ))
  have hcomp := (hsymm.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mpr hentry
  refine hcomp.congr (Filter.Eventually.of_forall fun w => ?_)
  exact entry_one_bad w

end Aux332393

theorem OMA.solution : type_of% @OMA.S_mo_332393.main := by
  exact ⟨Aux332393.not_forall_integrable,
    fun n lam hlam i j => Aux332393.diagonal_part lam hlam i j⟩
