import OMAStatements.S_mo_503875

/-!
# Constructive inverse for conditional expectation in a uniform-interval coupling

Proves `OMA.S_mo_503875.main` via Tonelli-Fubini identities for `spread` and `box`,
`L^1` approximation of integrable functions on `[0, 1]` by symmetric box averages,
telescoping of the first-scale residual iteration, and an `L^1` lower bound for every
preimage.

-- Problem: Inverting the conditional expectation for some coupling
-- Upstream: formal-conjectures statements/mo-503875.lean:0 (declaration OMA.S_mo_503875.main)
-- Credit: @PrimordialAA
-/

namespace OMA.Mo503875

open MeasureTheory Set Filter OMA.S_mo_503875
open scoped Topology BigOperators ENNReal NNReal

private instance instIsFiniteMeasureUnitVol : IsFiniteMeasure unitVol := by
  unfold unitVol
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private lemma unitVol_univ : unitVol univ = 1 := by
  unfold unitVol
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma ae_mem_Icc_unitVol : ∀ᵐ t ∂unitVol, t ∈ Icc (0 : ℝ) 1 := by
  unfold unitVol
  exact ae_restrict_mem measurableSet_Icc

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hnn : ∀ n, 0 ≤ f n)
    (htop : (∑' n, ENNReal.ofReal (f n)) ≠ ⊤) : Summable f := by
  let g : ℕ → ℝ≥0 := fun n => ⟨f n, hnn n⟩
  have h1 : (∑' n, (g n : ℝ≥0∞)) ≠ ⊤ := by
    convert htop using 1
    congr 1
    funext n
    exact (ENNReal.ofReal_eq_coe_nnreal (hnn n)).symm
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h1)

private lemma width_pos (n : ℕ) : 0 < width n := by
  unfold width
  positivity

private lemma width_le_half {n : ℕ} (hn : 1 ≤ n) : width n ≤ 1 / 2 := by
  unfold width
  calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ = 1 / 2 := pow_one _

private lemma lengthAt_eq (n : ℕ) (t : ℝ) :
    lengthAt n t = max (min 1 (t + width n) - max 0 (t - width n)) 0 := by
  unfold lengthAt unitVol
  rw [Measure.real, Measure.restrict_apply measurableSet_closedBall,
    Real.closedBall_eq_Icc, Icc_inter_Icc, Real.volume_Icc, ENNReal.toReal_ofReal']
  rw [min_comm (t + width n) 1, max_comm (t - width n) 0]

private lemma continuous_lengthAt (n : ℕ) : Continuous (lengthAt n) := by
  have h : lengthAt n = fun t => max (min 1 (t + width n) - max 0 (t - width n)) 0 :=
    funext (lengthAt_eq n)
  rw [h]
  fun_prop

private lemma measurable_lengthAt (n : ℕ) : Measurable (lengthAt n) :=
  (continuous_lengthAt n).measurable

private lemma lengthAt_nonneg (n : ℕ) (t : ℝ) : 0 ≤ lengthAt n t :=
  measureReal_nonneg

private lemma lengthAt_le_two_width (n : ℕ) (t : ℝ) : lengthAt n t ≤ 2 * width n := by
  rw [lengthAt_eq]
  have hw := width_pos n
  refine max_le ?_ (by linarith)
  have h1 : min 1 (t + width n) ≤ t + width n := min_le_right _ _
  have h2 : t - width n ≤ max 0 (t - width n) := le_max_right _ _
  linarith

private lemma width_le_lengthAt {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    width n ≤ lengthAt n t := by
  rw [lengthAt_eq]
  refine le_trans ?_ (le_max_left _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [width, pow_zero]
    have h1 : min 1 (t + 1) = 1 := min_eq_left (by linarith [ht.1])
    have h2 : max 0 (t - 1) = 0 := max_eq_left (by linarith [ht.2])
    linarith
  · have hw : width n ≤ 1 / 2 := width_le_half hn
    by_cases hhalf : t ≤ 1 / 2
    · have h1 : min 1 (t + width n) = t + width n := min_eq_right (by linarith)
      have h2 : max 0 (t - width n) ≤ t := max_le ht.1 (by linarith [width_pos n])
      linarith
    · have h1 : t ≤ min 1 (t + width n) := le_min ht.2 (by linarith [width_pos n])
      have h2 : max 0 (t - width n) = t - width n := max_eq_right (by linarith)
      linarith

private lemma lengthAt_pos_of_mem {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < lengthAt n t :=
  lt_of_lt_of_le (width_pos n) (width_le_lengthAt ht)

private lemma lengthAt_zero_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lengthAt 0 t = 1 := by
  rw [lengthAt_eq]
  simp only [width, pow_zero]
  have h1 : min 1 (t + 1) = 1 := min_eq_left (by linarith [ht.1])
  have h2 : max 0 (t - 1) = 0 := max_eq_left (by linarith [ht.2])
  rw [h1, h2]
  norm_num

private lemma ae_lengthAt_pos (n : ℕ) : ∀ᵐ t ∂unitVol, 0 < lengthAt n t :=
  ae_mem_Icc_unitVol.mono fun _ ht => lengthAt_pos_of_mem ht

private lemma ofReal_lengthAt (n : ℕ) (t : ℝ) :
    ENNReal.ofReal (lengthAt n t) = unitVol (Metric.closedBall t (width n)) := by
  unfold lengthAt
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private def band (n : ℕ) : Set (ℝ × ℝ) := {p | dist p.1 p.2 ≤ width n}

private lemma measurableSet_band (n : ℕ) : MeasurableSet (band n) :=
  (isClosed_le continuous_dist continuous_const).measurableSet

private lemma mem_band_iff (n : ℕ) (x t : ℝ) :
    (x, t) ∈ band n ↔ t ∈ Metric.closedBall x (width n) := by
  simp [band, Metric.mem_closedBall, dist_comm]

private lemma mem_band_iff_left (n : ℕ) (x t : ℝ) :
    (x, t) ∈ band n ↔ x ∈ Metric.closedBall t (width n) := by
  simp [band, Metric.mem_closedBall]

private lemma integrable_spread_kernel (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Integrable ((band n).indicator (fun p : ℝ × ℝ => h p.2 / lengthAt n p.2))
      (unitVol.prod unitVol) := by
  have hmeas : AEStronglyMeasurable
      ((band n).indicator (fun p : ℝ × ℝ => h p.2 / lengthAt n p.2))
      (unitVol.prod unitVol) := by
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_band n)
    have hdiv : (fun p : ℝ × ℝ => h p.2 / lengthAt n p.2) =
        fun p : ℝ × ℝ => h p.2 * (lengthAt n p.2)⁻¹ := by
      funext p; rw [div_eq_mul_inv]
    rw [hdiv]
    exact (hh.aestronglyMeasurable.comp_snd).mul
      ((measurable_lengthAt n).inv.aestronglyMeasurable.comp_snd)
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.enorm]
  have hinner : ∀ᵐ t ∂unitVol,
      (∫⁻ x, ‖(band n).indicator (fun p : ℝ × ℝ => h p.2 / lengthAt n p.2) (x, t)‖ₑ ∂unitVol) =
      ‖h t‖ₑ := by
    filter_upwards [ae_lengthAt_pos n] with t ht
    have hpt : (fun x => ‖(band n).indicator (fun p : ℝ × ℝ => h p.2 / lengthAt n p.2) (x, t)‖ₑ) =
        (Metric.closedBall t (width n)).indicator (fun _ => ‖h t / lengthAt n t‖ₑ) := by
      funext x
      by_cases hx : x ∈ Metric.closedBall t (width n)
      · rw [indicator_of_mem hx, indicator_of_mem ((mem_band_iff_left n x t).mpr hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt (mem_band_iff_left n x t).mp hx),
          enorm_zero]
    rw [hpt, lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    rw [← ofReal_lengthAt n t, Real.enorm_eq_ofReal_abs, abs_div,
      abs_of_pos ht, ENNReal.ofReal_div_of_pos ht,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
      Real.enorm_eq_ofReal_abs]
  rw [lintegral_congr_ae hinner]
  exact hh.hasFiniteIntegral

private lemma integrable_spread (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Integrable (spread n h) unitVol := by
  have hK := integrable_spread_kernel n hh
  refine hK.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
  unfold spread
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t ∈ Metric.closedBall x (width n)
  · rw [indicator_of_mem ht, indicator_of_mem ((mem_band_iff n x t).mpr ht)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt (mem_band_iff n x t).mp ht)]

private lemma integral_spread (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    ∫ x, spread n h x ∂unitVol = ∫ t, h t ∂unitVol := by
  have hK := integrable_spread_kernel n hh
  have hL : (fun x => ∫ t, (band n).indicator (fun p : ℝ × ℝ => h p.2 / lengthAt n p.2) (x, t)
      ∂unitVol) = spread n h := by
    funext x
    unfold spread
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t ∈ Metric.closedBall x (width n)
    · rw [indicator_of_mem ht, indicator_of_mem ((mem_band_iff n x t).mpr ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (mt (mem_band_iff n x t).mp ht)]
  rw [← hL]
  have hK' : Integrable (Function.uncurry
      (fun x t => (band n).indicator (fun p : ℝ × ℝ => h p.2 / lengthAt n p.2) (x, t)))
      (unitVol.prod unitVol) := by
    convert hK using 1
    funext ⟨x, t⟩
    rfl
  rw [integral_integral_swap hK']
  refine integral_congr_ae ?_
  filter_upwards [ae_lengthAt_pos n] with t ht
  have hpt : (fun x => (band n).indicator (fun p : ℝ × ℝ => h p.2 / lengthAt n p.2) (x, t)) =
      (Metric.closedBall t (width n)).indicator (fun _ => h t / lengthAt n t) := by
    funext x
    by_cases hx : x ∈ Metric.closedBall t (width n)
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_band_iff_left n x t).mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (mem_band_iff_left n x t).mp hx)]
  rw [hpt, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  change lengthAt n t * (h t / lengthAt n t) = h t
  exact mul_div_cancel₀ _ ht.ne'

private lemma spread_nonneg_of_ae (n : ℕ) {h : ℝ → ℝ} (hpos : ∀ᵐ t ∂unitVol, 0 ≤ h t) (x : ℝ) :
    0 ≤ spread n h x := by
  unfold spread
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_of_ae hpos, ae_restrict_of_ae (ae_lengthAt_pos n)] with t ht hlen
  exact div_nonneg ht hlen.le

private lemma abs_spread_le (n : ℕ) (h : ℝ → ℝ) (x : ℝ) :
    |spread n h x| ≤ spread n (fun t => |h t|) x := by
  unfold spread
  calc |∫ t in Metric.closedBall x (width n), h t / lengthAt n t ∂unitVol|
      ≤ ∫ t in Metric.closedBall x (width n), |h t / lengthAt n t| ∂unitVol :=
        abs_integral_le_integral_abs
    _ = ∫ t in Metric.closedBall x (width n), |h t| / lengthAt n t ∂unitVol := by
        refine setIntegral_congr_ae measurableSet_closedBall ?_
        filter_upwards [ae_lengthAt_pos n] with t ht _
        rw [abs_div, abs_of_pos ht]

private lemma spread_zero_eq {h : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    spread 0 h x = ∫ t, h t ∂unitVol := by
  unfold spread
  have hsub : Icc (0 : ℝ) 1 ⊆ Metric.closedBall x (width 0) := by
    intro t ht
    rw [Real.closedBall_eq_Icc, width, pow_zero]
    exact ⟨by linarith [ht.1, hx.2], by linarith [ht.2, hx.1]⟩
  have h1 : unitVol.restrict (Metric.closedBall x (width 0)) = unitVol := by
    unfold unitVol
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_eq_right.mpr hsub]
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Icc_unitVol] with t ht
  rw [lengthAt_zero_of_mem ht, div_one]

private lemma marginal_props {ρ : ℕ → ℝ → ℝ} (hρ : SourceLaw ρ) :
    Integrable (marginal ρ) unitVol ∧
      (∫ x, marginal ρ x ∂unitVol) = 1 ∧
      ∀ᵐ x ∂unitVol, 0 < marginal ρ x := by
  rcases hρ with ⟨hρ_int, hρ_pos, hρ_sum⟩
  have hsp_int : ∀ n, Integrable (spread n (ρ n)) unitVol :=
    fun n => integrable_spread n (hρ_int n)
  have hsp_nonneg : ∀ n x, 0 ≤ spread n (ρ n) x :=
    fun n x => spread_nonneg_of_ae n ((hρ_pos n).mono fun _ h => h.le) x
  have hsp_eq : ∀ n, ∫ x, spread n (ρ n) x ∂unitVol = ∫ t, ρ n t ∂unitVol :=
    fun n => integral_spread n (hρ_int n)
  have hnorm_sum : Summable (fun n => ∫ x, ‖spread n (ρ n) x‖ ∂unitVol) := by
    have hcongr : (fun n => ∫ x, ‖spread n (ρ n) x‖ ∂unitVol) = fun n => ∫ t, ρ n t ∂unitVol := by
      funext n
      rw [← hsp_eq n]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact Real.norm_of_nonneg (hsp_nonneg n x)
    rw [hcongr]
    exact hρ_sum.summable
  have hlint_ne_top : (∑' n, ∫⁻ x, ‖spread n (ρ n) x‖ₑ ∂unitVol) ≠ ⊤ := by
    have hcongr : (fun n => ∫⁻ x, ‖spread n (ρ n) x‖ₑ ∂unitVol) =
        fun n => ENNReal.ofReal (∫ t, ρ n t ∂unitVol) := by
      funext n
      rw [← hsp_eq n, ← ofReal_integral_norm_eq_lintegral_enorm (hsp_int n)]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact Real.norm_of_nonneg (hsp_nonneg n x)
    rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg]
    · exact ENNReal.ofReal_ne_top
    · intro n
      exact integral_nonneg_of_ae ((hρ_pos n).mono fun _ h => h.le)
    · exact hρ_sum.summable
  have hmarg_int : Integrable (marginal ρ) unitVol := by
    refine ⟨AEStronglyMeasurable.tsum (fun n => (hsp_int n).aestronglyMeasurable), ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x, ‖marginal ρ x‖ₑ ∂unitVol
        ≤ ∫⁻ x, ∑' n, ‖spread n (ρ n) x‖ₑ ∂unitVol :=
          lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
      _ = ∑' n, ∫⁻ x, ‖spread n (ρ n) x‖ₑ ∂unitVol :=
          lintegral_tsum fun n => (hsp_int n).aestronglyMeasurable.enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hlint_ne_top
  have hmarg_eq : ∫ x, marginal ρ x ∂unitVol = 1 := by
    unfold marginal
    rw [← integral_tsum_of_summable_integral_norm hsp_int hnorm_sum]
    simp_rw [hsp_eq]
    exact hρ_sum.tsum_eq
  have hmarg_pos : ∀ᵐ x ∂unitVol, 0 < marginal ρ x := by
    have hsum_ae : ∀ᵐ x ∂unitVol, Summable (fun n => spread n (ρ n) x) := by
      have hfin : (∫⁻ x, ∑' n, ENNReal.ofReal (spread n (ρ n) x) ∂unitVol) < ⊤ := by
        rw [lintegral_tsum fun n => (hsp_int n).aemeasurable.ennreal_ofReal]
        have hcongr : (fun n => ∫⁻ x, ENNReal.ofReal (spread n (ρ n) x) ∂unitVol) =
            fun n => ∫⁻ x, ‖spread n (ρ n) x‖ₑ ∂unitVol := by
          funext n
          refine lintegral_congr fun x => ?_
          rw [Real.enorm_eq_ofReal (hsp_nonneg n x)]
        rw [hcongr]
        exact lt_top_iff_ne_top.mpr hlint_ne_top
      have hlt := ae_lt_top' (AEMeasurable.tsum fun n =>
        (hsp_int n).aemeasurable.ennreal_ofReal) hfin.ne
      filter_upwards [hlt] with x hx
      exact summable_of_tsum_ofReal_ne_top (fun n => hsp_nonneg n x) hx.ne
    have h0_pos : 0 < ∫ t, ρ 0 t ∂unitVol := by
      refine (integral_pos_iff_support_of_nonneg_ae ((hρ_pos 0).mono fun _ h => h.le)
        (hρ_int 0)).mpr ?_
      have hsupp : Function.support (ρ 0) =ᵐ[unitVol] (univ : Set ℝ) := by
        filter_upwards [hρ_pos 0] with t ht
        exact propext ⟨fun _ => trivial, fun _ => ht.ne'⟩
      rw [measure_congr hsupp, unitVol_univ]
      exact zero_lt_one
    filter_upwards [ae_mem_Icc_unitVol, hsum_ae] with x hx hxsum
    unfold marginal
    calc 0 < ∫ t, ρ 0 t ∂unitVol := h0_pos
      _ = spread 0 (ρ 0) x := (spread_zero_eq hx).symm
      _ ≤ ∑' n, spread n (ρ n) x :=
          hxsum.le_tsum 0 (fun n _ => hsp_nonneg n x)
  exact ⟨hmarg_int, hmarg_eq, hmarg_pos⟩

private lemma integrable_box (n : ℕ) {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Integrable (box n h) unitVol := by
  have hK : Integrable ((band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * h p.2))
      (unitVol.prod unitVol) := by
    have hmeas : AEStronglyMeasurable
        ((band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * h p.2))
        (unitVol.prod unitVol) :=
      (hh.aestronglyMeasurable.comp_snd.const_mul _).indicator (measurableSet_band n)
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.enorm]
    have hle : ∀ t,
        (∫⁻ x, ‖(band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * h p.2) (x, t)‖ₑ ∂unitVol) ≤
        ‖(2 * width n)⁻¹‖ₑ * ‖h t‖ₑ := by
      intro t
      calc ∫⁻ x, ‖(band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * h p.2) (x, t)‖ₑ ∂unitVol
          ≤ ∫⁻ _x, ‖(2 * width n)⁻¹ * h t‖ₑ ∂unitVol := by
            refine lintegral_mono fun x => ?_
            by_cases hx : (x, t) ∈ band n
            · rw [indicator_of_mem hx]
            · rw [indicator_of_notMem hx, enorm_zero]; exact bot_le
        _ = ‖(2 * width n)⁻¹ * h t‖ₑ * unitVol univ := lintegral_const _
        _ = ‖(2 * width n)⁻¹‖ₑ * ‖h t‖ₑ := by rw [unitVol_univ, mul_one, enorm_mul]
    calc ∫⁻ t, ∫⁻ x, ‖(band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * h p.2) (x, t)‖ₑ
          ∂unitVol ∂unitVol
        ≤ ∫⁻ t, ‖(2 * width n)⁻¹‖ₑ * ‖h t‖ₑ ∂unitVol := lintegral_mono hle
      _ = ‖(2 * width n)⁻¹‖ₑ * ∫⁻ t, ‖h t‖ₑ ∂unitVol := lintegral_const_mul' _ _ enorm_ne_top
      _ < ⊤ := ENNReal.mul_lt_top enorm_lt_top hh.hasFiniteIntegral
  refine hK.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
  unfold box
  rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t ∈ Metric.closedBall x (width n)
  · rw [indicator_of_mem ht, indicator_of_mem ((mem_band_iff n x t).mpr ht)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt (mem_band_iff n x t).mp ht)]

private noncomputable def box0 (n : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 * width n)⁻¹ * ∫ t in Metric.closedBall x (width n), u t ∂volume

private lemma box_eq_box0_indicator (n : ℕ) (h : ℝ → ℝ) (x : ℝ) :
    box n h x = box0 n ((Icc (0 : ℝ) 1).indicator h) x := by
  unfold box box0 unitVol
  congr 1
  rw [Measure.restrict_restrict measurableSet_closedBall, inter_comm,
    ← Measure.restrict_restrict measurableSet_Icc, ← integral_indicator measurableSet_Icc]

private lemma integrable_box0_kernel (n : ℕ) {u : ℝ → ℝ} (hu : Integrable u volume) :
    Integrable ((band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * u p.2))
      (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      ((band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * u p.2))
      (volume.prod volume) :=
    (hu.aestronglyMeasurable.comp_snd.const_mul _).indicator (measurableSet_band n)
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.enorm]
  have hinner : ∀ t,
      (∫⁻ x, ‖(band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * u p.2) (x, t)‖ₑ ∂volume) =
      ‖u t‖ₑ := by
    intro t
    have hpt : (fun x => ‖(band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * u p.2) (x, t)‖ₑ) =
        (Metric.closedBall t (width n)).indicator (fun _ => ‖(2 * width n)⁻¹ * u t‖ₑ) := by
      funext x
      by_cases hx : x ∈ Metric.closedBall t (width n)
      · rw [indicator_of_mem hx, indicator_of_mem ((mem_band_iff_left n x t).mpr hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt (mem_band_iff_left n x t).mp hx),
          enorm_zero]
    rw [hpt, lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      Real.closedBall_eq_Icc, Real.volume_Icc]
    have h2w : 0 < 2 * width n := by linarith [width_pos n]
    have hdiff : t + width n - (t - width n) = 2 * width n := by ring
    rw [hdiff, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr h2w.le),
      ENNReal.ofReal_inv_of_pos h2w, mul_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2w).ne' ENNReal.ofReal_ne_top, one_mul]
  simp_rw [hinner]
  exact hu.hasFiniteIntegral

private lemma integrable_box0 (n : ℕ) {u : ℝ → ℝ} (hu : Integrable u volume) :
    Integrable (box0 n u) volume := by
  have hK := integrable_box0_kernel n hu
  refine hK.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
  unfold box0
  rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t ∈ Metric.closedBall x (width n)
  · rw [indicator_of_mem ht, indicator_of_mem ((mem_band_iff n x t).mpr ht)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt (mem_band_iff n x t).mp ht)]

private lemma integral_abs_box0_le (n : ℕ) {u : ℝ → ℝ} (hu : Integrable u volume) :
    ∫ x, |box0 n u x| ∂volume ≤ ∫ t, |u t| ∂volume := by
  have hKa := integrable_box0_kernel n hu.abs
  have h1 := integrable_box0 n hu
  have h2 := integrable_box0 n hu.abs
  have hle : ∀ x, |box0 n u x| ≤ box0 n (fun t => |u t|) x := by
    intro x
    unfold box0
    have h2w : 0 ≤ (2 * width n)⁻¹ := inv_nonneg.mpr (by linarith [width_pos n])
    rw [abs_mul, abs_of_nonneg h2w]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs h2w
  have heq : ∫ x, box0 n (fun t => |u t|) x ∂volume = ∫ t, |u t| ∂volume := by
    have hL : (fun x => ∫ t, (band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * |u p.2|) (x, t)
        ∂volume) = box0 n (fun t => |u t|) := by
      funext x; unfold box0
      rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Metric.closedBall x (width n)
      · rw [indicator_of_mem ht, indicator_of_mem ((mem_band_iff n x t).mpr ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt (mem_band_iff n x t).mp ht)]
    rw [← hL]
    have hKa' : Integrable (Function.uncurry
        (fun x t => (band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * |u p.2|) (x, t)))
        (volume.prod volume) := by
      convert hKa using 1
      funext ⟨x, t⟩
      rfl
    rw [integral_integral_swap hKa']
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have hpt : (fun x => (band n).indicator (fun p : ℝ × ℝ => (2 * width n)⁻¹ * |u p.2|) (x, t)) =
        (Metric.closedBall t (width n)).indicator (fun _ => (2 * width n)⁻¹ * |u t|) := by
      funext x
      by_cases hx : x ∈ Metric.closedBall t (width n)
      · rw [indicator_of_mem hx, indicator_of_mem ((mem_band_iff_left n x t).mpr hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt (mem_band_iff_left n x t).mp hx)]
    rw [hpt, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
      Measure.real, Real.closedBall_eq_Icc, Real.volume_Icc]
    have h2w : 0 < 2 * width n := by linarith [width_pos n]
    have hdiff : t + width n - (t - width n) = 2 * width n := by ring
    rw [hdiff, ENNReal.toReal_ofReal h2w.le, ← mul_assoc, mul_inv_cancel₀ h2w.ne', one_mul]
  calc ∫ x, |box0 n u x| ∂volume
      ≤ ∫ x, box0 n (fun t => |u t|) x ∂volume := integral_mono h1.abs h2 hle
    _ = ∫ t, |u t| ∂volume := heq

private lemma abs_sub_box0_le_of_uc {φ : ℝ → ℝ}
    (hφ_int : Integrable φ volume) {n : ℕ} {ε : ℝ}
    (hδ : ∀ a b : ℝ, dist a b ≤ width n → |φ a - φ b| ≤ ε) (x : ℝ) :
    |φ x - box0 n φ x| ≤ ε := by
  have h2w : 0 < 2 * width n := by linarith [width_pos n]
  have hfin : volume (Metric.closedBall x (width n)) ≠ ⊤ := by
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hvol : volume.real (Metric.closedBall x (width n)) = 2 * width n := by
    rw [Measure.real, Real.closedBall_eq_Icc, Real.volume_Icc]
    have hdiff : x + width n - (x - width n) = 2 * width n := by ring
    rw [hdiff, ENNReal.toReal_ofReal h2w.le]
  have hconst : φ x = (2 * width n)⁻¹ * ∫ _t in Metric.closedBall x (width n), φ x ∂volume := by
    rw [setIntegral_const, smul_eq_mul, hvol, ← mul_assoc, inv_mul_cancel₀ h2w.ne', one_mul]
  have hconst_int : Integrable (fun _ : ℝ => φ x)
      (volume.restrict (Metric.closedBall x (width n))) :=
    integrableOn_const (hs := hfin)
  unfold box0
  rw [hconst, ← mul_sub, ← integral_sub hconst_int hφ_int.integrableOn]
  rw [abs_mul, abs_of_pos (inv_pos.mpr h2w)]
  calc (2 * width n)⁻¹ * |∫ t in Metric.closedBall x (width n), (φ x - φ t) ∂volume|
      ≤ (2 * width n)⁻¹ * ∫ t in Metric.closedBall x (width n), |φ x - φ t| ∂volume :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr h2w.le)
    _ ≤ (2 * width n)⁻¹ * ∫ _t in Metric.closedBall x (width n), ε ∂volume := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2w.le)
        refine setIntegral_mono_on (hconst_int.sub hφ_int.integrableOn).abs
          (integrableOn_const (hs := hfin)) measurableSet_closedBall ?_
        intro t ht
        rw [Metric.mem_closedBall, dist_comm] at ht
        exact hδ x t ht
    _ = ε := by
        rw [setIntegral_const, smul_eq_mul, hvol, ← mul_assoc, inv_mul_cancel₀ h2w.ne', one_mul]

private lemma tendsto_cost_sub_box {h : ℝ → ℝ} (hh : Integrable h unitVol) :
    Tendsto (fun n => cost (fun x => h x - box n h x)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let h0 : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator h
  have hh0 : Integrable h0 volume := (integrable_indicator_iff measurableSet_Icc).mpr hh
  obtain ⟨φ, hφ_supp, hφ_close, hφ_cont, hφ_int⟩ :=
    hh0.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by linarith)
  have hφ_uc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  rw [Metric.uniformContinuous_iff] at hφ_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hφ_uc (ε / 4) (by linarith)
  have hwidth_tendsto : Tendsto width atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hwidth_tendsto
  obtain ⟨N, hN⟩ := hwidth_tendsto (δ / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hwn_lt : width n < δ := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (width_pos n)] at h1
    linarith
  have hcost_nonneg : 0 ≤ cost (fun x => h x - box n h x) :=
    integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hcost_nonneg]
  have hbox_sub : ∀ x, box0 n h0 x - box0 n φ x = box0 n (fun t => h0 t - φ t) x := by
    intro x; unfold box0
    rw [← mul_sub, ← integral_sub hh0.integrableOn hφ_int.integrableOn]
  have htri : ∀ x ∈ Icc (0 : ℝ) 1,
      |h x - box n h x| ≤ |h0 x - φ x| + |φ x - box0 n φ x| + |box0 n (fun t => h0 t - φ t) x| := by
    intro x hx
    rw [box_eq_box0_indicator]
    have hx0 : h0 x = h x := indicator_of_mem hx h
    rw [← hx0]
    calc |h0 x - box0 n h0 x|
        = |(h0 x - φ x) + (φ x - box0 n φ x) - (box0 n h0 x - box0 n φ x)| := by ring_nf
      _ ≤ |(h0 x - φ x) + (φ x - box0 n φ x)| + |box0 n h0 x - box0 n φ x| := abs_sub _ _
      _ ≤ |h0 x - φ x| + |φ x - box0 n φ x| + |box0 n h0 x - box0 n φ x| := by
          linarith [abs_add_le (h0 x - φ x) (φ x - box0 n φ x)]
      _ = |h0 x - φ x| + |φ x - box0 n φ x| + |box0 n (fun t => h0 t - φ t) x| := by
          rw [hbox_sub]
  have hφ_err : ∀ x, |φ x - box0 n φ x| ≤ ε / 4 := fun x =>
    abs_sub_box0_le_of_uc hφ_int
      (fun a b hab => by simpa [Real.dist_eq] using (hδ (lt_of_le_of_lt hab hwn_lt)).le) x
  have h1int : Integrable (fun x => |h0 x - φ x|) unitVol := (hh0.sub hφ_int).abs.integrableOn
  have h2int : Integrable (fun x => |φ x - box0 n φ x|) unitVol :=
    (hφ_int.sub (integrable_box0 n hφ_int)).abs.integrableOn
  have h3int : Integrable (fun x => |box0 n (fun t => h0 t - φ t) x|) unitVol :=
    (integrable_box0 n (hh0.sub hφ_int)).abs.integrableOn
  have h12int : Integrable (fun x => |h0 x - φ x| + |φ x - box0 n φ x|) unitVol :=
    h1int.add h2int
  have hterm1 : ∫ x, |h0 x - φ x| ∂unitVol ≤ ε / 4 := by
    calc ∫ x, |h0 x - φ x| ∂unitVol
        ≤ ∫ x, |h0 x - φ x| ∂volume :=
          setIntegral_le_integral (hh0.sub hφ_int).abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      _ ≤ ε / 4 := by simpa [Real.norm_eq_abs] using hφ_close
  have hterm2 : ∫ x, |φ x - box0 n φ x| ∂unitVol ≤ ε / 4 := by
    calc ∫ x, |φ x - box0 n φ x| ∂unitVol
        ≤ ∫ _x, (ε / 4) ∂unitVol := integral_mono h2int (integrable_const _) hφ_err
      _ = ε / 4 := by rw [integral_const, smul_eq_mul, Measure.real, unitVol_univ]; norm_num
  have hterm3 : ∫ x, |box0 n (fun t => h0 t - φ t) x| ∂unitVol ≤ ε / 4 := by
    calc ∫ x, |box0 n (fun t => h0 t - φ t) x| ∂unitVol
        ≤ ∫ x, |box0 n (fun t => h0 t - φ t) x| ∂volume :=
          setIntegral_le_integral (integrable_box0 n (hh0.sub hφ_int)).abs
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      _ ≤ ∫ t, |h0 t - φ t| ∂volume := integral_abs_box0_le n (hh0.sub hφ_int)
      _ ≤ ε / 4 := by simpa [Real.norm_eq_abs] using hφ_close
  calc cost (fun x => h x - box n h x)
      ≤ ∫ x, ((|h0 x - φ x| + |φ x - box0 n φ x|) + |box0 n (fun t => h0 t - φ t) x|) ∂unitVol := by
        refine integral_mono_ae (hh.sub (integrable_box n hh)).abs (h12int.add h3int) ?_
        filter_upwards [ae_mem_Icc_unitVol] with x hx
        exact htri x hx
    _ = (∫ x, |h0 x - φ x| ∂unitVol) + (∫ x, |φ x - box0 n φ x| ∂unitVol) +
        (∫ x, |box0 n (fun t => h0 t - φ t) x| ∂unitVol) := by
        rw [integral_add h12int h3int, integral_add h1int h2int]
    _ ≤ ε / 4 + ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

private lemma firstScale_spec {q : ℝ} (hq : 0 < q) (lo : ℕ) {h : ℝ → ℝ}
    (hh : Integrable h unitVol) :
    lo ≤ firstScale q lo h ∧
      cost (fun x => h x - box (firstScale q lo h) h x) ≤ q * cost h := by
  have hne : {n : ℕ | lo ≤ n ∧ cost (fun x => h x - box n h x) ≤ q * cost h}.Nonempty := by
    by_cases hc : cost h = 0
    · refine ⟨lo, le_rfl, ?_⟩
      have hzero : h =ᵐ[unitVol] 0 := by
        have h1 : ∫ t, |h t| ∂unitVol = 0 := hc
        have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hh.abs).mp h1
        filter_upwards [h2] with t ht
        exact abs_eq_zero.mp ht
      have hbox0 : ∀ x, box lo h x = 0 := by
        intro x
        unfold box
        have h3 : ∫ t in Metric.closedBall x (width lo), h t ∂unitVol = 0 := by
          rw [setIntegral_congr_ae measurableSet_closedBall (hzero.mono fun t ht _ => ht)]
          simp
        rw [h3, mul_zero]
      have hsub0 : (fun x => |h x - box lo h x|) =ᵐ[unitVol] (fun _ => (0 : ℝ)) := by
        filter_upwards [hzero] with x hx
        simp [hx, hbox0 x]
      unfold cost
      rw [integral_congr_ae hsub0, integral_zero]
      have : ∫ t, |h t| ∂unitVol = 0 := hc
      rw [this, mul_zero]
    · have hcpos : 0 < cost h := lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) (Ne.symm hc)
      have htend := tendsto_cost_sub_box hh
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨N, hN⟩ := htend (q * cost h) (mul_pos hq hcpos)
      refine ⟨max lo N, le_max_left _ _, ?_⟩
      have h1 := hN (max lo N) (le_max_right _ _)
      have hnn : 0 ≤ cost (fun x => h x - box (max lo N) h x) :=
        integral_nonneg fun _ => abs_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
      exact h1.le
  exact Nat.sInf_mem hne

private lemma iteration_props {q : ℝ} (hq : 0 < q) {F : ℝ → ℝ} (hF : Integrable F unitVol) :
    ∀ j : ℕ,
      Integrable (S_mo_503875.residual q F j) unitVol ∧
      cost (S_mo_503875.residual q F j) ≤ q ^ j * cost F ∧
      (iteration q F j).1 ≤ scale q F j := by
  intro j
  induction j with
  | zero =>
    have hspec := firstScale_spec hq 0 hF
    refine ⟨hF, ?_, hspec.1⟩
    change cost F ≤ q ^ 0 * cost F
    simp
  | succ j ih =>
    rcases ih with ⟨hint_j, hcost_j, _⟩
    have hspec_j := firstScale_spec hq (iteration q F j).1 hint_j
    have hres_eq : S_mo_503875.residual q F (j + 1) =
        fun x => S_mo_503875.residual q F j x - box (scale q F j) (S_mo_503875.residual q F j) x :=
      rfl
    have hint_next : Integrable (S_mo_503875.residual q F (j + 1)) unitVol := by
      rw [hres_eq]
      exact hint_j.sub (integrable_box _ hint_j)
    have hcost_next : cost (S_mo_503875.residual q F (j + 1)) ≤ q ^ (j + 1) * cost F := by
      rw [hres_eq, pow_succ']
      calc cost (fun x => S_mo_503875.residual q F j x -
              box (scale q F j) (S_mo_503875.residual q F j) x)
          ≤ q * cost (S_mo_503875.residual q F j) := hspec_j.2
        _ ≤ q * (q ^ j * cost F) := mul_le_mul_of_nonneg_left hcost_j hq.le
        _ = q * q ^ j * cost F := by ring
    have hspec_next := firstScale_spec hq (iteration q F (j + 1)).1 hint_next
    exact ⟨hint_next, hcost_next, hspec_next.1⟩

private lemma scale_strictMono {q : ℝ} (hq : 0 < q) {F : ℝ → ℝ} (hF : Integrable F unitVol) :
    StrictMono (scale q F) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h1 := (iteration_props hq hF (j + 1)).2.2
  change scale q F j + 1 ≤ scale q F (j + 1) at h1
  omega

private lemma lift_mul_rho_ae {ρ : ℕ → ℝ → ℝ} (hρ : SourceLaw ρ)
    {q : ℝ} (hq : 0 < q) {F : ℝ → ℝ} (hF : Integrable F unitVol) (j : ℕ) :
    (fun t => lift q F ρ (scale q F j) t * ρ (scale q F j) t) =ᵐ[unitVol]
      fun t => S_mo_503875.residual q F j t * lengthAt (scale q F j) t /
        (2 * width (scale q F j)) := by
  have hinj := (scale_strictMono hq hF).injective
  have hext : lift q F ρ (scale q F j) = fun t =>
      S_mo_503875.residual q F j t * lengthAt (scale q F j) t /
        (2 * width (scale q F j) * ρ (scale q F j) t) := by
    unfold lift
    exact hinj.extend_apply _ _ j
  filter_upwards [hρ.2.1 (scale q F j)] with t ht
  rw [hext]
  have hne : ρ (scale q F j) t ≠ 0 := ht.ne'
  field_simp [hne]

private lemma lift_mul_rho_outside {ρ : ℕ → ℝ → ℝ} {q : ℝ} {F : ℝ → ℝ}
    {n : ℕ} (hn : n ∉ range (scale q F)) :
    (fun t => lift q F ρ n t * ρ n t) = 0 := by
  funext t
  unfold lift
  rw [Function.extend_apply' _ _ _ hn]
  simp

private lemma lift_hasSum_ae {ρ : ℕ → ℝ → ℝ} (hρ : SourceLaw ρ)
    {F : ℝ → ℝ} (hF : Integrable F unitVol) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∀ᵐ x ∂unitVol,
      HasSum (fun n => spread n (fun t => lift q F ρ n t * ρ n t) x) (F x) := by
  have hinj : Function.Injective (scale q F) := (scale_strictMono hq hF).injective
  have hgeom : Summable (fun j : ℕ => q ^ j * cost F) :=
    (summable_geometric_of_lt_one hq.le hq1).mul_right (cost F)
  have h_spread_at : ∀ j x,
      spread (scale q F j) (fun t => lift q F ρ (scale q F j) t * ρ (scale q F j) t) x =
        S_mo_503875.residual q F j x - S_mo_503875.residual q F (j + 1) x := by
    intro j x
    have hsub_eq : S_mo_503875.residual q F j x - S_mo_503875.residual q F (j + 1) x =
        box (scale q F j) (S_mo_503875.residual q F j) x := by
      change S_mo_503875.residual q F j x -
        (S_mo_503875.residual q F j x - box (scale q F j) (S_mo_503875.residual q F j) x) = _
      ring
    rw [hsub_eq]
    unfold spread box
    rw [← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_closedBall ?_
    filter_upwards [lift_mul_rho_ae hρ hq hF j, ae_lengthAt_pos (scale q F j)] with t ht hlen _
    rw [ht]
    have hne : lengthAt (scale q F j) t ≠ 0 := hlen.ne'
    field_simp [hne]
  have h_spread_out : ∀ n ∉ range (scale q F), ∀ x,
      spread n (fun t => lift q F ρ n t * ρ n t) x = 0 := by
    intro n hn x
    unfold spread
    rw [lift_mul_rho_outside hn]
    simp
  have hlint_fin : (∫⁻ x, ∑' j, ENNReal.ofReal |S_mo_503875.residual q F j x| ∂unitVol) < ⊤ := by
    rw [lintegral_tsum fun j => ((iteration_props hq hF j).1).abs.aemeasurable.ennreal_ofReal]
    have hle : ∀ j, (∫⁻ x, ENNReal.ofReal |S_mo_503875.residual q F j x| ∂unitVol) ≤
        ENNReal.ofReal (q ^ j * cost F) := by
      intro j
      rw [← ofReal_integral_eq_lintegral_ofReal ((iteration_props hq hF j).1).abs
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (iteration_props hq hF j).2.1
    calc ∑' j, ∫⁻ x, ENNReal.ofReal |S_mo_503875.residual q F j x| ∂unitVol
        ≤ ∑' j, ENNReal.ofReal (q ^ j * cost F) := ENNReal.tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' j, q ^ j * cost F) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (pow_nonneg hq.le j)
            (integral_nonneg fun _ => abs_nonneg _)) hgeom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_fin := ae_lt_top' (AEMeasurable.tsum fun j =>
    ((iteration_props hq hF j).1).abs.aemeasurable.ennreal_ofReal) hlint_fin.ne
  filter_upwards [hae_fin] with x hx
  have hsum_abs : Summable (fun j => |S_mo_503875.residual q F j x|) :=
    summable_of_tsum_ofReal_ne_top (fun _ => abs_nonneg _) hx.ne
  have hres_zero : Tendsto (fun j => S_mo_503875.residual q F j x) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [Real.norm_eq_abs] using hsum_abs.tendsto_atTop_zero)
  have hsum_diff : Summable (fun j =>
      S_mo_503875.residual q F j x - S_mo_503875.residual q F (j + 1) x) :=
    hsum_abs.of_abs.sub ((summable_nat_add_iff 1).mpr hsum_abs.of_abs)
  have hhasSum_j : HasSum (fun j =>
      S_mo_503875.residual q F j x - S_mo_503875.residual q F (j + 1) x) (F x) := by
    rw [hsum_diff.hasSum_iff_tendsto_nat]
    have hpart : ∀ N, (∑ j ∈ Finset.range N,
        (S_mo_503875.residual q F j x - S_mo_503875.residual q F (j + 1) x)) =
        F x - S_mo_503875.residual q F N x := fun N =>
      Finset.sum_range_sub' (fun j => S_mo_503875.residual q F j x) N
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub hres_zero
  have hhasSum_j' : HasSum (fun j =>
      spread (scale q F j) (fun t => lift q F ρ (scale q F j) t * ρ (scale q F j) t) x) (F x) := by
    simpa only [h_spread_at] using hhasSum_j
  exact (hinj.hasSum_iff (fun n hn => h_spread_out n hn x)).mp hhasSum_j'

private lemma lift_preimage_and_norm {ρ : ℕ → ℝ → ℝ} (hρ : SourceLaw ρ)
    {f : ℝ → ℝ} (hf : Integrable (fun x => f x * marginal ρ x) unitVol)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    let F := fun x => f x * marginal ρ x
    let g := lift q F ρ
    Preimage ρ g f ∧ inputNorm ρ g ≤ cost F / (1 - q) := by
  intro F g
  have hF : Integrable F unitVol := hf
  have hinj : Function.Injective (scale q F) := (scale_strictMono hq hF).injective
  have h_int_at : ∀ j, Integrable (fun t => g (scale q F j) t * ρ (scale q F j) t) unitVol := by
    intro j
    have hres_int := (iteration_props hq hF j).1
    refine Integrable.congr ?_ (lift_mul_rho_ae hρ hq hF j).symm
    refine Integrable.mono' hres_int.abs ?_ ?_
    · exact ((hres_int.aemeasurable.mul
        (measurable_lengthAt _).aemeasurable).div_const _).aestronglyMeasurable
    · filter_upwards with t
      have h2w : 0 < 2 * width (scale q F j) := by linarith [width_pos (scale q F j)]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h2w, abs_of_nonneg (lengthAt_nonneg _ _)]
      have hle : lengthAt (scale q F j) t / (2 * width (scale q F j)) ≤ 1 :=
        (div_le_one h2w).mpr (lengthAt_le_two_width _ _)
      calc |S_mo_503875.residual q F j t| * lengthAt (scale q F j) t / (2 * width (scale q F j))
          = |S_mo_503875.residual q F j t| *
              (lengthAt (scale q F j) t / (2 * width (scale q F j))) := by ring
        _ ≤ |S_mo_503875.residual q F j t| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = |S_mo_503875.residual q F j t| := mul_one _
  have h_int : ∀ n, Integrable (fun t => g n t * ρ n t) unitVol := by
    intro n
    by_cases hn : n ∈ range (scale q F)
    · rcases hn with ⟨j, rfl⟩
      exact h_int_at j
    · rw [lift_mul_rho_outside hn]
      exact integrable_zero _ _ _
  have h_cost_at : ∀ j, cost (fun t => g (scale q F j) t * ρ (scale q F j) t) ≤ q ^ j * cost F := by
    intro j
    have hres_int := (iteration_props hq hF j).1
    have hres_cost := (iteration_props hq hF j).2.1
    have h1 : cost (fun t => g (scale q F j) t * ρ (scale q F j) t) ≤
        cost (S_mo_503875.residual q F j) := by
      unfold cost
      refine integral_mono_ae (h_int_at j).abs hres_int.abs ?_
      filter_upwards [lift_mul_rho_ae hρ hq hF j] with t ht
      rw [ht]
      have h2w : 0 < 2 * width (scale q F j) := by linarith [width_pos (scale q F j)]
      rw [abs_div, abs_mul, abs_of_pos h2w, abs_of_nonneg (lengthAt_nonneg _ _)]
      have hle : lengthAt (scale q F j) t / (2 * width (scale q F j)) ≤ 1 :=
        (div_le_one h2w).mpr (lengthAt_le_two_width _ _)
      calc |S_mo_503875.residual q F j t| * lengthAt (scale q F j) t / (2 * width (scale q F j))
          = |S_mo_503875.residual q F j t| *
              (lengthAt (scale q F j) t / (2 * width (scale q F j))) := by ring
        _ ≤ |S_mo_503875.residual q F j t| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = |S_mo_503875.residual q F j t| := mul_one _
    exact le_trans h1 hres_cost
  have hgeom : Summable (fun j : ℕ => q ^ j * cost F) :=
    (summable_geometric_of_lt_one hq.le hq1).mul_right (cost F)
  have h_sum_j : Summable (fun j => cost (fun t => g (scale q F j) t * ρ (scale q F j) t)) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) h_cost_at hgeom
  have h_zero_out : ∀ n ∉ range (scale q F), cost (fun t => g n t * ρ n t) = 0 := by
    intro n hn
    unfold cost
    rw [lift_mul_rho_outside hn]
    simp
  have h_sum_n : Summable (fun n => cost (fun t => g n t * ρ n t)) :=
    (hinj.summable_iff h_zero_out).mp h_sum_j
  have h_norm_le : inputNorm ρ g ≤ cost F / (1 - q) := by
    unfold inputNorm
    have hsupp : Function.support (fun n => cost (fun t => g n t * ρ n t)) ⊆ range (scale q F) := by
      intro n hn
      by_contra hmem
      exact hn (h_zero_out n hmem)
    have htsum_eq : (∑' n, cost (fun t => g n t * ρ n t)) =
        ∑' j, cost (fun t => g (scale q F j) t * ρ (scale q F j) t) :=
      (hinj.tsum_eq hsupp).symm
    rw [htsum_eq]
    calc ∑' j, cost (fun t => g (scale q F j) t * ρ (scale q F j) t)
        ≤ ∑' j, q ^ j * cost F := h_sum_j.tsum_le_tsum h_cost_at hgeom
      _ = (∑' j, q ^ j) * cost F := tsum_mul_right
      _ = (1 - q)⁻¹ * cost F := by rw [tsum_geometric_of_lt_one hq.le hq1]
      _ = cost F / (1 - q) := by ring
  exact ⟨⟨h_int, h_sum_n, lift_hasSum_ae hρ hF hq hq1⟩, h_norm_le⟩

private lemma cost_le_inputNorm {ρ other : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : Integrable (fun x => f x * marginal ρ x) unitVol)
    (hpre : Preimage ρ other f) :
    cost (fun x => f x * marginal ρ x) ≤ inputNorm ρ other := by
  rcases hpre with ⟨h_int, h_sum, h_hasSum⟩
  let F := fun x => f x * marginal ρ x
  have hle_ae : ∀ᵐ x ∂unitVol,
      ENNReal.ofReal |F x| ≤ ∑' n, ENNReal.ofReal (spread n (fun t => |other n t * ρ n t|) x) := by
    filter_upwards [h_hasSum] with x hx
    calc ENNReal.ofReal |F x|
        = ‖F x‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      _ = ‖∑' n, spread n (fun t => other n t * ρ n t) x‖ₑ := by rw [hx.tsum_eq]
      _ ≤ ∑' n, ‖spread n (fun t => other n t * ρ n t) x‖ₑ := enorm_tsum_le_tsum_enorm
      _ ≤ ∑' n, ENNReal.ofReal (spread n (fun t => |other n t * ρ n t|) x) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (abs_spread_le n _ x)
  have h_cost_nonneg : ∀ n, 0 ≤ cost (fun t => other n t * ρ n t) :=
    fun _ => integral_nonneg fun _ => abs_nonneg _
  have h_in_nonneg : 0 ≤ inputNorm ρ other := tsum_nonneg h_cost_nonneg
  have h_lhs : ENNReal.ofReal (cost F) = ∫⁻ x, ENNReal.ofReal |F x| ∂unitVol :=
    ofReal_integral_eq_lintegral_ofReal hf.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have h_rhs : (∑' n, ∫⁻ x, ENNReal.ofReal (spread n (fun t => |other n t * ρ n t|) x) ∂unitVol) =
      ENNReal.ofReal (inputNorm ρ other) := by
    have hterm : ∀ n,
        (∫⁻ x, ENNReal.ofReal (spread n (fun t => |other n t * ρ n t|) x) ∂unitVol) =
        ENNReal.ofReal (cost (fun t => other n t * ρ n t)) := by
      intro n
      have hsp_int := integrable_spread n (h_int n).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hsp_int
        (Filter.Eventually.of_forall fun x =>
          spread_nonneg_of_ae n (Filter.Eventually.of_forall fun _ => abs_nonneg _) x)]
      rw [integral_spread n (h_int n).abs]
      rfl
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg h_cost_nonneg h_sum).symm
  have hineq : ENNReal.ofReal (cost F) ≤ ENNReal.ofReal (inputNorm ρ other) := by
    rw [h_lhs, ← h_rhs, ← lintegral_tsum fun n =>
      (integrable_spread n (h_int n).abs).aemeasurable.ennreal_ofReal]
    exact lintegral_mono_ae hle_ae
  exact (ENNReal.ofReal_le_ofReal_iff h_in_nonneg).mp hineq

theorem main_proof : ∀ (ρ : ℕ → ℝ → ℝ) (_hρ : SourceLaw ρ) (f : ℝ → ℝ)
    (_hf : Integrable (fun x => f x * marginal ρ x) unitVol) (q : ℝ) (_hq : 0 < q) (_hq1 : q < 1),
    let F := fun x => f x * marginal ρ x
    let g := lift q F ρ
    (Integrable (marginal ρ) unitVol ∧ (∫ x, marginal ρ x ∂unitVol) = 1 ∧
      ∀ᵐ x ∂unitVol, 0 < marginal ρ x) ∧
    StrictMono (scale q F) ∧ (∀ j, cost (S_mo_503875.residual q F j) ≤ q^j * cost F) ∧
    Preimage ρ g f ∧ inputNorm ρ g ≤ cost F / (1-q) ∧
    (∀ᵐ x ∂unitVol, (∑' n, spread n (fun t => g n t * ρ n t) x) / marginal ρ x = f x) ∧
    ∀ other, Preimage ρ other f → cost F ≤ inputNorm ρ other := by
  intro ρ hρ f hf q hq hq1
  dsimp only
  have hmarg := marginal_props hρ
  have hmono := scale_strictMono hq hf
  have hiter := fun j => (iteration_props hq hf j).2.1
  have ⟨hpre, hnorm⟩ := lift_preimage_and_norm hρ hf hq hq1
  have hdiv : ∀ᵐ x ∂unitVol,
      (∑' n, spread n (fun t => lift q (fun x => f x * marginal ρ x) ρ n t * ρ n t) x) /
        marginal ρ x = f x := by
    filter_upwards [hpre.2.2, hmarg.2.2] with x hxs hmpos
    rw [hxs.tsum_eq, mul_div_cancel_right₀ _ hmpos.ne']
  exact ⟨hmarg, hmono, hiter, hpre, hnorm, hdiv, fun other ho => cost_le_inputNorm hf ho⟩

end OMA.Mo503875

theorem OMA.solution : type_of% @OMA.S_mo_503875.main :=
  OMA.Mo503875.main_proof
