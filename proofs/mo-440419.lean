import OMAStatements.S_mo_440419
import Mathlib

/-!
# Proof for `mo-440419`

Proves `OMA.S_mo_440419.main`:
1. `P d 1 t x = ((heat d t x : ℝ) : ℂ)` by transporting the integral from `EuclideanSpace ℝ (Fin d)`
   to `Fin d → ℝ` via `PiLp.volume_preserving_toLp`, factoring via
   `MeasureTheory.integral_fintype_prod_volume_eq_prod`, and evaluating each 1D factor with
   `integral_cexp_quadratic`.
2. For `s ∈ [1/2, 1)`, `‖P d s t x - P d 1 t x‖` is bounded uniformly in `x` by
   `(2 * π)⁻¹ ^ d * ∫ ξ, |exp (-t * ‖ξ‖^(2*s)) - exp (-t * ‖ξ‖^2)|`, which converges to `0` as
   `s → 1⁻` by dominated convergence (`MeasureTheory.tendsto_integral_filter_of_dominated_convergence`)
   with integrable dominating function `2 * exp (t - t * ‖ξ‖)`.
-/

open MeasureTheory Filter Topology

namespace OMA.P_mo_440419

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => Real.exp (-c * |u|)) := by
  let g : ℝ → ℝ := Set.indicator (Set.Ioi 0) (fun u => Real.exp (-c * u))
  have hIoi : IntegrableOn (fun u => Real.exp (-c * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hg : Integrable g := hIoi.integrable_indicator measurableSet_Ioi
  have hg_neg : Integrable (fun u => g (-u)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hg
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-c * |u|)) volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  refine (hg.add hg_neg).mono' hmeas ?_
  have hu0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff]
  filter_upwards [hu0] with u hu0
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases lt_or_gt_of_ne hu0 with hu | hu
  · have hu' : -u ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (neg_pos.mpr hu)
    have hg1 : 0 ≤ g u := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    have hg2 : g (-u) = Real.exp (-c * (-u)) := Set.indicator_of_mem hu' _
    rw [abs_of_neg hu]
    linarith
  · have hu' : u ∈ Set.Ioi 0 := Set.mem_Ioi.mpr hu
    have hg1 : g u = Real.exp (-c * u) := Set.indicator_of_mem hu' _
    have hg2 : 0 ≤ g (-u) := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    rw [abs_of_nonneg hu.le]
    linarith

private lemma norm_le_sum_abs {d : ℕ} (v : Fin d → ℝ) :
    ∑ i : Fin d, |v i| ≤ Real.sqrt (max (d : ℝ) 1) * ‖WithLp.toLp 2 v‖ := by
  have hsq : (∑ i : Fin d, |v i|) ^ 2 ≤ max (d : ℝ) 1 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun i => |v i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h1
    have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun i _ => sq_nonneg (v i)))
  have h0 : 0 ≤ Real.sqrt (max (d : ℝ) 1) * ‖WithLp.toLp 2 v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq2 : (∑ i : Fin d, |v i|) ^ 2 ≤ (Real.sqrt (max (d : ℝ) 1) * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h0).mp hsq2

private lemma integrable_exp_neg_mul_norm (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (-t * ‖ξ‖)) := by
  let c : ℝ := t / Real.sqrt (max (d : ℝ) 1)
  have hmax : 0 < max (d : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc : 0 < c := div_pos ht (Real.sqrt_pos.mpr hmax)
  have hprod : Integrable (fun v : Fin d → ℝ => ∏ i : Fin d, Real.exp (-c * |v i|)) := by
    have hpi := Integrable.fintype_prod (E := ℝ) (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ u => Real.exp (-c * |u|)) (fun _ => integrable_exp_neg_mul_abs hc)
    simpa [MeasureTheory.volume_pi] using hpi
  have hmeas_v : AEStronglyMeasurable
      (fun v : Fin d → ℝ => Real.exp (-t * ‖WithLp.toLp 2 v‖)) volume :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.norm))).aestronglyMeasurable
  have hint_v : Integrable (fun v : Fin d → ℝ => Real.exp (-t * ‖WithLp.toLp 2 v‖)) volume := by
    refine hprod.mono' hmeas_v (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum := norm_le_sum_abs v
    have hmul : c * ∑ i : Fin d, |v i| ≤ t * ‖WithLp.toLp 2 v‖ := by
      calc
        c * ∑ i : Fin d, |v i|
            ≤ c * (Real.sqrt (max (d : ℝ) 1) * ‖WithLp.toLp 2 v‖) :=
              mul_le_mul_of_nonneg_left hsum hc.le
        _ = t * ‖WithLp.toLp 2 v‖ := by
            dsimp [c]
            field_simp [(Real.sqrt_pos.mpr hmax).ne']
    have hrew : (∑ i : Fin d, -c * |v i|) = -(c * ∑ i : Fin d, |v i|) := by
      rw [← Finset.mul_sum, neg_mul]
    linarith
  have hemb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.measurableEmbedding
  have hmp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  exact (hmp.integrable_comp_emb hemb).mpr hint_v

private lemma integrable_exp_sub_neg_mul_norm (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => 2 * Real.exp (t - t * ‖ξ‖)) := by
  have h1 : (fun ξ : EuclideanSpace ℝ (Fin d) => 2 * Real.exp (t - t * ‖ξ‖)) =
      fun ξ => (2 * Real.exp t) * Real.exp (-t * ‖ξ‖) := by
    ext ξ
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [h1]
  exact (integrable_exp_neg_mul_norm d ht).const_mul _

private lemma exp_sub_bound {t s : ℝ} (ht : 0 < t) (hs1 : 1 / 2 ≤ s) (_hs2 : s ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-t * ‖ξ‖ ^ (2 * s)) ≤ Real.exp (t - t * ‖ξ‖) := by
  refine Real.exp_le_exp.mpr ?_
  by_cases hξ : ‖ξ‖ ≤ 1
  · have h0 : 0 ≤ ‖ξ‖ ^ (2 * s) := Real.rpow_nonneg (norm_nonneg _) _
    have h1 : -t * ‖ξ‖ ^ (2 * s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h0
    have h2 : 0 ≤ t - t * ‖ξ‖ := by nlinarith
    linarith
  · have hξ1 : 1 ≤ ‖ξ‖ := le_of_not_ge hξ
    have hpow : ‖ξ‖ ≤ ‖ξ‖ ^ (2 * s) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith : (1 : ℝ) ≤ 2 * s)
    nlinarith

private lemma P_one_eq_heat (d : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    OMA.S_mo_440419.P d 1 t x = ((OMA.S_mo_440419.heat d t x : ℝ) : ℂ) := by
  unfold OMA.S_mo_440419.P OMA.S_mo_440419.heat
  have hint_eq :
      (∫ ξ : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
            ((Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))) : ℝ) : ℂ)) =
        ∫ v : Fin d → ℝ, ∏ i : Fin d,
          Complex.exp ((-t : ℂ) * (v i : ℂ) ^ 2 +
            (Complex.I * (x.ofLp i : ℂ)) * (v i : ℂ) + 0) := by
    have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph.measurableEmbedding
    have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) volume volume :=
      PiLp.volume_preserving_toLp (Fin d)
    rw [← hmp.integral_comp hemb]
    congr 1
    ext v
    have hinner : inner ℝ x (WithLp.toLp 2 v) = ∑ i : Fin d, x.ofLp i * v i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [inner, mul_comm]
      rfl
    have hnorm : ‖WithLp.toLp 2 v‖ ^ (2 * (1 : ℝ)) = ∑ i : Fin d, v i ^ 2 := by
      rw [mul_one, Real.rpow_two, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hinner, hnorm, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_sum, ← Complex.exp_add]
    simp only [Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, ← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_pow]
    ring
  rw [hint_eq, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ)
    (fun i u => Complex.exp ((-t : ℂ) * (u : ℂ) ^ 2 +
      (Complex.I * (x.ofLp i : ℂ)) * (u : ℂ) + 0))]
  have hb : (-(t : ℂ)).re < 0 := by simpa using ht
  have h1d : ∀ i : Fin d,
      (∫ u : ℝ, Complex.exp ((-t : ℂ) * (u : ℂ) ^ 2 +
        (Complex.I * (x.ofLp i : ℂ)) * (u : ℂ) + 0)) =
        ((Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-((x.ofLp i : ℂ) ^ 2) / (4 * (t : ℂ))) := by
    intro i
    rw [integral_cexp_quadratic hb (Complex.I * (x.ofLp i : ℂ)) 0]
    congr 1
    · simp
    · congr 1
      have hI2 : (Complex.I * (x.ofLp i : ℂ)) ^ 2 = -((x.ofLp i : ℂ) ^ 2) := by
        rw [mul_pow, Complex.I_sq]
        ring
      rw [hI2]
      ring
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi_t : ((Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [← Complex.ofReal_div, hhalf, ← Complex.ofReal_cpow (div_pos Real.pi_pos ht).le,
      ← Real.sqrt_eq_rpow]
  have hpre :
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d * (((Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ)) ^ d =
        (((4 * Real.pi * t) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hpi_t, ← mul_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_pow]
    congr 1
    have hbase : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / t) =
        (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
      have h4pt : 0 < 4 * Real.pi * t := by positivity
      rw [Real.rpow_neg h4pt.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi), ← Real.sqrt_inv,
        ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
      congr 1
      field_simp [Real.pi_pos.ne', ht.ne']
      ring
    rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hexp :
      (∏ i : Fin d, Complex.exp (-((x.ofLp i : ℂ) ^ 2) / (4 * (t : ℂ)))) =
        ((Real.exp (-‖x‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [← Complex.exp_sum, Complex.ofReal_exp]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sum,
      Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [← mul_assoc, hpre, hexp, Complex.ofReal_mul]

end OMA.P_mo_440419

theorem OMA.solution : type_of% @OMA.S_mo_440419.main := by
  intro d t ht ε hε
  let C : ℝ := (2 * Real.pi)⁻¹ ^ d
  have hC : 0 < C := pow_pos (inv_pos.mpr (by positivity)) d
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s ξ => |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ 2)|
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ => 2 * Real.exp (t - t * ‖ξ‖)
  have hF_meas : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1),
      AEStronglyMeasurable (F s) volume := by
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
    have hcont : Continuous (F s) := by
      refine Continuous.abs ?_
      refine (Real.continuous_exp.comp ?_).sub (Real.continuous_exp.comp ?_)
      · exact continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr (by linarith [hs.1]))
      · exact continuous_const.mul (continuous_norm.pow 2)
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1),
      ∀ᵐ ξ ∂volume, ‖F s ξ‖ ≤ bound ξ := by
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := OMA.P_mo_440419.exp_sub_bound ht hs.1 hs.2.le ξ
    have h2 : Real.exp (-t * ‖ξ‖ ^ 2) ≤ Real.exp (t - t * ‖ξ‖) := by
      simpa [Real.rpow_two] using
        OMA.P_mo_440419.exp_sub_bound ht (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl ξ
    have hp1 : 0 ≤ Real.exp (-t * ‖ξ‖ ^ (2 * s)) := (Real.exp_pos _).le
    have hp2 : 0 ≤ Real.exp (-t * ‖ξ‖ ^ 2) := (Real.exp_pos _).le
    dsimp [F, bound]
    rw [abs_le]
    constructor <;> linarith
  have hbound_int : Integrable bound volume :=
    OMA.P_mo_440419.integrable_exp_sub_neg_mul_norm d ht
  have hlim : ∀ᵐ ξ ∂volume,
      Tendsto (fun s => F s ξ) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    have hlim_exp : Tendsto (fun s : ℝ => Real.exp (-t * ‖ξ‖ ^ (2 * s)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (Real.exp (-t * ‖ξ‖ ^ 2))) := by
      by_cases hξ : ‖ξ‖ = 0
      · have hIoo : Set.Ioo (1 / 2 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
          Ioo_mem_nhdsLT (by norm_num)
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hIoo] with s hs
        rw [hξ, Real.zero_rpow (by linarith [hs.1]), zero_pow (by norm_num)]
      · have hcont_pow : ContinuousAt (fun s : ℝ => ‖ξ‖ ^ (2 * s)) 1 :=
          ContinuousAt.rpow continuousAt_const (continuousAt_const.mul continuousAt_id) (Or.inl hξ)
        have hcont_exp : ContinuousAt (fun s : ℝ => Real.exp (-t * ‖ξ‖ ^ (2 * s))) 1 :=
          (Real.continuous_exp.continuousAt).comp (continuousAt_const.mul hcont_pow)
        simpa [Real.rpow_two] using hcont_exp.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_sub : Tendsto (fun s : ℝ => |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ 2)|)
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds |Real.exp (-t * ‖ξ‖ ^ 2) - Real.exp (-t * ‖ξ‖ ^ 2)|) :=
      continuous_abs.continuousAt.tendsto.comp (hlim_exp.sub tendsto_const_nhds)
    simpa [F] using hlim_sub
  have htend_int : Tendsto (fun s : ℝ => ∫ ξ, F s ξ) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    have h0 := tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ => (0 : ℝ))
      bound hF_meas h_bound hbound_int hlim
    simpa using h0
  have h_small : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1), ∫ ξ, F s ξ < ε / C :=
    htend_int.eventually (gt_mem_nhds (div_pos hε hC))
  have hIco : Set.Ico (1 / 2 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Ico_mem_nhdsLT (by norm_num)
  filter_upwards [h_small, hIco] with s hs_int hs_range
  intro x
  rw [← OMA.P_mo_440419.P_one_eq_heat d ht x]
  unfold OMA.S_mo_440419.P
  let g_s : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
    Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      ((Real.exp (-t * ‖ξ‖ ^ (2 * s)) : ℝ) : ℂ)
  let g_1 : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
    Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      ((Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))) : ℝ) : ℂ)
  have hint_gs : Integrable g_s volume := by
    have hmeas : AEStronglyMeasurable g_s volume := by
      refine Continuous.aestronglyMeasurable ?_
      refine (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul ?_
      exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr (by linarith [hs_range.1]))))
    refine hbound_int.mono' hmeas (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [g_s, bound]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hle := OMA.P_mo_440419.exp_sub_bound ht hs_range.1 hs_range.2.le ξ
    linarith [Real.exp_pos (t - t * ‖ξ‖)]
  have hint_g1 : Integrable g_1 volume := by
    have hmeas : AEStronglyMeasurable g_1 volume := by
      refine Continuous.aestronglyMeasurable ?_
      refine (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul ?_
      exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr (by norm_num))))
    refine hbound_int.mono' hmeas (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [g_1, bound]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hle := OMA.P_mo_440419.exp_sub_bound ht (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl ξ
    linarith [Real.exp_pos (t - t * ‖ξ‖)]
  have hFs_int : Integrable (F s) volume := by
    refine hbound_int.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (Continuous.abs ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.rpow_const fun _ => Or.inr (by linarith [hs_range.1])))).sub
        (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      have h1 := OMA.P_mo_440419.exp_sub_bound ht hs_range.1 hs_range.2.le ξ
      have h2 : Real.exp (-t * ‖ξ‖ ^ 2) ≤ Real.exp (t - t * ‖ξ‖) := by
        simpa [Real.rpow_two] using
          OMA.P_mo_440419.exp_sub_bound ht (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl ξ
      have hp1 : 0 ≤ Real.exp (-t * ‖ξ‖ ^ (2 * s)) := (Real.exp_pos _).le
      have hp2 : 0 ≤ Real.exp (-t * ‖ξ‖ ^ 2) := (Real.exp_pos _).le
      dsimp [F, bound]
      rw [abs_le]
      constructor <;> linarith
  change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d * (∫ ξ, g_s ξ) -
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d * (∫ ξ, g_1 ξ)‖ < ε
  calc
    ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d * (∫ ξ, g_s ξ) -
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d * (∫ ξ, g_1 ξ)‖
        = ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d‖ * ‖∫ ξ, g_s ξ - g_1 ξ‖ := by
          rw [← mul_sub, norm_mul, integral_sub hint_gs hint_g1]
    _ = C * ‖∫ ξ, g_s ξ - g_1 ξ‖ := by
          congr 1
          rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ C * (∫ ξ, ‖g_s ξ - g_1 ξ‖) := by
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hC.le
    _ = C * (∫ ξ, F s ξ) := by
          congr 2
          ext ξ
          dsimp [g_s, g_1, F]
          rw [← mul_sub, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, mul_one, Real.rpow_two]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hs_int hC
    _ = ε := mul_div_cancel₀ ε hC.ne'
