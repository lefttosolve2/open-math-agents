import OMAStatements.S_mo_344653

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators NNReal ENNReal

namespace OMA_344653

abbrev IsBM {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) : Prop :=
  OMA.S_mo_344653.IsBrownian P W

/-! ### Section 1: Basic Brownian transformations (zero-anchored, negation, shift, rescale) -/

lemma isBM_sub_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBM P W) :
    IsBM P (fun t ω => W t ω - W 0 ω) := by
  rcases hW with ⟨hmeas, _, hcont, hgauss, hindep⟩
  refine ⟨fun t => (hmeas t).sub (hmeas 0), ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun ω => sub_self (W 0 ω)
  · intro ω
    exact (hcont ω).sub continuous_const
  · intro s t hst
    have heq : (fun ω => (W t ω - W 0 ω) - (W s ω - W 0 ω)) = (fun ω => W t ω - W s ω) := by
      ext ω; ring
    rw [heq]
    exact hgauss s t hst
  · intro n u hu
    have heq : (fun (i : Fin n) (ω : Ω) =>
        (W (u i.succ) ω - W 0 ω) - (W (u i.castSucc) ω - W 0 ω)) =
        (fun (i : Fin n) (ω : Ω) => W (u i.succ) ω - W (u i.castSucc) ω) := by
      ext i ω; ring
    rw [heq]
    exact hindep n u hu

lemma isBM_neg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBM P W) :
    IsBM P (fun t ω => -W t ω) := by
  rcases hW with ⟨hmeas, h0, hcont, hgauss, hindep⟩
  refine ⟨fun t => (hmeas t).neg, ?_, fun ω => (hcont ω).neg, ?_, ?_⟩
  · filter_upwards [h0] with ω hω
    simp [hω]
  · intro s t hst
    have hsub_meas : Measurable (fun ω => W t ω - W s ω) := (hmeas t).sub (hmeas s)
    have heq : (fun ω => -W t ω - -W s ω) = Neg.neg ∘ (fun ω => W t ω - W s ω) := by
      ext ω; simp [Function.comp, sub_eq_add_neg]; ring
    rw [heq, ← Measure.map_map measurable_neg hsub_meas,
      hgauss s t hst, gaussianReal_map_neg, neg_zero]
  · intro n u hu
    have hind := hindep n u hu
    have heq : (fun (i : Fin n) (ω : Ω) => -W (u i.succ) ω - -W (u i.castSucc) ω) =
        (fun (i : Fin n) (ω : Ω) => -(W (u i.succ) ω - W (u i.castSucc) ω)) := by
      ext i ω; ring
    rw [heq]
    exact hind.comp (fun _ x => -x) (fun _ => measurable_neg)

lemma isBM_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBM P W) (t₀ : ℝ≥0) :
    IsBM P (fun t ω => W (t₀ + t) ω - W t₀ ω) := by
  rcases hW with ⟨hmeas, _, hcont, hgauss, hindep⟩
  refine ⟨fun t => (hmeas (t₀ + t)).sub (hmeas t₀), ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun ω => by simp
  · intro ω
    exact ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  · intro s t hst
    have heq : (fun ω => (W (t₀ + t) ω - W t₀ ω) - (W (t₀ + s) ω - W t₀ ω)) =
        (fun ω => W (t₀ + t) ω - W (t₀ + s) ω) := by
      ext ω; ring
    rw [heq]
    have hst' : t₀ + s ≤ t₀ + t := add_le_add_right hst t₀
    have hsub : (t₀ + t) - (t₀ + s) = t - s := by
      ext
      simp [NNReal.coe_sub hst', NNReal.coe_sub hst]
    rw [← hsub]
    exact hgauss (t₀ + s) (t₀ + t) hst'
  · intro n u hu
    have hu' : Monotone (fun i => t₀ + u i) := fun _ _ hab => add_le_add_right (hu hab) t₀
    have heq : (fun (i : Fin n) (ω : Ω) =>
        (W (t₀ + u i.succ) ω - W t₀ ω) - (W (t₀ + u i.castSucc) ω - W t₀ ω)) =
        (fun (i : Fin n) (ω : Ω) => W (u i.succ + t₀) ω - W (u i.castSucc + t₀) ω) := by
      ext i ω; simp only [add_comm]; ring
    have heq2 : (fun (i : Fin n) (ω : Ω) => W (u i.succ + t₀) ω - W (u i.castSucc + t₀) ω) =
        (fun (i : Fin n) (ω : Ω) => W (t₀ + u i.succ) ω - W (t₀ + u i.castSucc) ω) := by
      ext i ω; simp only [add_comm]
    rw [heq, heq2]
    exact hindep n (fun i => t₀ + u i) hu'

lemma isBM_rescale {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBM P W) {c : ℝ} (hc : 0 < c) :
    IsBM P (fun t ω => c⁻¹ * W (⟨c ^ 2, sq_nonneg c⟩ * t) ω) := by
  rcases hW with ⟨hmeas, h0, hcont, hgauss, hindep⟩
  let c2 : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  refine ⟨fun t => measurable_const.mul (hmeas (c2 * t)), ?_, ?_, ?_, ?_⟩
  · filter_upwards [h0] with ω hω
    have h0' : c2 * 0 = 0 := mul_zero c2
    rw [h0', hω, mul_zero]
  · intro ω
    exact continuous_const.mul ((hcont ω).comp (continuous_const.mul continuous_id))
  · intro s t hst
    have hmul_le : c2 * s ≤ c2 * t := mul_le_mul_of_nonneg_left hst zero_le
    have hmul_meas : Measurable (fun x : ℝ => c⁻¹ * x) := measurable_const.mul measurable_id
    have hsub_meas : Measurable (fun ω => W (c2 * t) ω - W (c2 * s) ω) :=
      (hmeas (c2 * t)).sub (hmeas (c2 * s))
    have heq : (fun ω => c⁻¹ * W (c2 * t) ω - c⁻¹ * W (c2 * s) ω) =
        (fun x : ℝ => c⁻¹ * x) ∘ (fun ω => W (c2 * t) ω - W (c2 * s) ω) := by
      ext ω; simp [Function.comp, mul_sub]
    rw [heq, ← Measure.map_map hmul_meas hsub_meas,
      hgauss (c2 * s) (c2 * t) hmul_le, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      have h1 : c ≠ 0 := ne_of_gt hc
      have hsub_eq : ((c2 * t - c2 * s : ℝ≥0) : ℝ) = c ^ 2 * ((t - s : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hmul_le, NNReal.coe_sub hst, NNReal.coe_mul, NNReal.coe_mul]
        have hc2 : (c2 : ℝ) = c ^ 2 := rfl
        rw [hc2]; ring
      rw [NNReal.coe_mul, NNReal.coe_mk, hsub_eq]
      field_simp [h1]
  · intro n u hu
    have hu' : Monotone (fun i => c2 * u i) :=
      fun _ _ hab => mul_le_mul_of_nonneg_left (hu hab) zero_le
    have heq : (fun (i : Fin n) (ω : Ω) =>
        c⁻¹ * W (c2 * u i.succ) ω - c⁻¹ * W (c2 * u i.castSucc) ω) =
        (fun (i : Fin n) (ω : Ω) => c⁻¹ * (W (c2 * u i.succ) ω - W (c2 * u i.castSucc) ω)) := by
      ext i ω; ring
    rw [heq]
    exact (hindep n (fun i => c2 * u i) hu').comp (fun _ x => c⁻¹ * x)
      (fun _ => measurable_const.mul measurable_id)

/-! ### Section 2: Gaussian elementary facts -/

lemma gaussianReal_singleton_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianReal μ v {x} = 0 := by
  rw [gaussianReal_apply_eq_integral μ hv]
  simp

lemma gaussianReal_Ioo_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal μ v (Ioo a b) := by
  rw [gaussianReal_apply_eq_integral μ hv, ENNReal.ofReal_pos]
  have hcont : Continuous (gaussianPDFReal μ v) := by
    unfold gaussianPDFReal; fun_prop
  have hint : IntegrableOn (gaussianPDFReal μ v) (Ioo a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hvol : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => le_of_lt (gaussianPDFReal_pos μ v x hv)) hint).mpr
    (by
      have hsub : Ioo a b ⊆ Function.support (gaussianPDFReal μ v) := fun x _ =>
        ne_of_gt (gaussianPDFReal_pos μ v x hv)
      rw [inter_eq_right.mpr hsub]
      exact hvol)

lemma gaussianReal_Ioi_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Ioi 0) = 1 / 2 := by
  have hneg : gaussianReal 0 v (Iio 0) = gaussianReal 0 v (Ioi 0) := by
    have hmap := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at hmap
    calc gaussianReal 0 v (Iio 0)
        = (Measure.map Neg.neg (gaussianReal 0 v)) (Iio 0) := by rw [hmap]
      _ = gaussianReal 0 v (Neg.neg ⁻¹' Iio 0) :=
          Measure.map_apply measurable_neg measurableSet_Iio
      _ = gaussianReal 0 v (Ioi 0) := by
          congr 1; ext x; simp
  have huniv : gaussianReal 0 v univ = 1 := measure_univ
  have hpart : (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
    exact lt_trichotomy x 0
  have hd1 : Disjoint (Iio (0 : ℝ)) ({0} ∪ Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_Iio] at hx1
    rcases hx2 with hx2 | hx2
    · rw [mem_singleton_iff] at hx2; subst hx2; exact lt_irrefl 0 hx1
    · rw [mem_Ioi] at hx2; exact lt_asymm hx1 hx2
  have hd2 : Disjoint ({0} : Set ℝ) (Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_singleton_iff] at hx1; subst hx1
    rw [mem_Ioi] at hx2; exact lt_irrefl 0 hx2
  have hsum : gaussianReal 0 v (Iio 0) + (gaussianReal 0 v {0} + gaussianReal 0 v (Ioi 0)) = 1 := by
    rw [← measure_union hd2 measurableSet_Ioi,
      ← measure_union hd1 ((measurableSet_singleton 0).union measurableSet_Ioi),
      ← hpart, huniv]
  rw [hneg, gaussianReal_singleton_zero 0 hv 0, zero_add] at hsum
  have h2 : (2 : ℝ≥0∞) * gaussianReal 0 v (Ioi 0) = 1 := by
    rw [two_mul]; exact hsum
  have hne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hnetop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc gaussianReal 0 v (Ioi 0)
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * gaussianReal 0 v (Ioi 0)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [h2]
    _ = 1 / 2 := by rw [mul_one, one_div]

lemma gaussianReal_Iio_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Iio 0) = 1 / 2 := by
  have hmap := gaussianReal_map_neg (μ := 0) (v := v)
  rw [neg_zero] at hmap
  calc gaussianReal 0 v (Iio 0)
      = (Measure.map Neg.neg (gaussianReal 0 v)) (Iio 0) := by rw [hmap]
    _ = gaussianReal 0 v (Neg.neg ⁻¹' Iio 0) :=
        Measure.map_apply measurable_neg measurableSet_Iio
    _ = gaussianReal 0 v (Ioi 0) := by congr 1; ext x; simp
    _ = 1 / 2 := gaussianReal_Ioi_eq_half hv

lemma gaussianReal_Iic_zero_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Iic 0) = 1 / 2 := by
  have h : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
  have hd : Disjoint (Iio (0 : ℝ)) {0} := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    rw [mem_singleton_iff] at hx2; subst hx2; exact lt_irrefl 0 (mem_Iio.mp hx1)
  rw [h, measure_union hd (measurableSet_singleton 0), gaussianReal_Iio_eq_half hv,
    gaussianReal_singleton_zero 0 hv 0, add_zero]

lemma gaussianReal_Ici_zero_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Ici 0) = 1 / 2 := by
  have h : Ici (0 : ℝ) = {0} ∪ Ioi 0 := by ext x; simp [le_iff_eq_or_lt, eq_comm]
  have hd : Disjoint ({0} : Set ℝ) (Ioi 0) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    rw [mem_singleton_iff] at hx1; subst hx1; exact lt_irrefl 0 (mem_Ioi.mp hx2)
  rw [h, measure_union hd measurableSet_Ioi, gaussianReal_singleton_zero 0 hv 0,
    zero_add, gaussianReal_Ioi_eq_half hv]

lemma gaussianReal_Iic_le_three_quarters (M : ℝ) :
    ∃ v₀ : ℝ≥0, 0 < v₀ ∧ ∀ v : ℝ≥0, v₀ ≤ v → gaussianReal 0 v (Iic M) ≤ 3 / 4 := by
  have htend : Tendsto (fun n : ℕ => gaussianReal 0 1 (Iic (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (gaussianReal 0 1 (⋂ n : ℕ, Iic (1 / ((n : ℝ) + 1))))) := by
    apply tendsto_measure_iInter_atTop
    · intro n; exact measurableSet_Iic.nullMeasurableSet
    · intro a b hab x hx
      rw [mem_Iic] at hx ⊢
      exact le_trans hx (one_div_le_one_div_of_le (by positivity) (by gcongr))
    · exact ⟨0, ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ _)) (by simp))⟩
  have hinter : (⋂ n : ℕ, Iic (1 / ((n : ℝ) + 1))) = Iic (0 : ℝ) := by
    ext x
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro h
      by_contra hx
      have hxpos : 0 < x := not_le.mp hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hxpos
      exact not_lt_of_ge (h n) hn
    · intro hx n
      exact le_trans hx (by positivity)
  rw [hinter, gaussianReal_Iic_zero_eq_half one_ne_zero] at htend
  have hlt : (1 / 2 : ℝ≥0∞) < 3 / 4 := by
    have h1 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    have h2 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h1, h2]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hev := (tendsto_order.mp htend).2 (3 / 4) hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let R : ℝ := max M 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let v₀ : ℝ≥0 := ⟨(R / δ) ^ 2, sq_nonneg _⟩
  refine ⟨v₀, ?_, ?_⟩
  · change (0 : ℝ) < (R / δ) ^ 2
    positivity
  · intro v hv
    have hv_pos : (0 : ℝ) < (v : ℝ) := lt_of_lt_of_le (by change (0 : ℝ) < (R / δ) ^ 2; positivity) hv
    have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
    have hM_le : M / Real.sqrt (v : ℝ) ≤ δ := by
      have h1 : R / δ ≤ Real.sqrt (v : ℝ) := by
        rw [← Real.sqrt_sq (div_nonneg (le_of_lt hR) (le_of_lt hδ))]
        exact Real.sqrt_le_sqrt hv
      rw [div_le_iff₀ hsqrt_pos]
      calc M ≤ R := le_max_left M 1
        _ = δ * (R / δ) := by field_simp [ne_of_gt hδ]
        _ ≤ δ * Real.sqrt (v : ℝ) := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ)
    have hmap : gaussianReal 0 v = Measure.map (fun x => Real.sqrt (v : ℝ) * x) (gaussianReal 0 1) := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp [Real.sq_sqrt (le_of_lt hv_pos)]
    have hmeas_mul : Measurable (fun x : ℝ => Real.sqrt (v : ℝ) * x) :=
      measurable_const.mul measurable_id
    rw [hmap, Measure.map_apply hmeas_mul measurableSet_Iic]
    have hsub : (fun x => Real.sqrt (v : ℝ) * x) ⁻¹' Iic M ⊆ Iic δ := by
      intro x hx
      simp only [mem_preimage, mem_Iic] at hx ⊢
      have : x ≤ M / Real.sqrt (v : ℝ) := (le_div_iff₀' hsqrt_pos).mpr hx
      exact le_trans this hM_le
    exact le_trans (measure_mono hsub) (le_of_lt (hN N le_rfl))

lemma gaussianReal_tail_chebyshev {v : ℝ≥0} {R : ℝ} (hR : 0 < R) :
    gaussianReal 0 v {x : ℝ | R ≤ |x|} ≤ ENNReal.ofReal ((v : ℝ) / R ^ 2) := by
  by_cases hv : v = 0
  · subst hv
    simp only [NNReal.coe_zero, zero_div, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    rw [gaussianReal_zero_var,
      Measure.dirac_apply' _ (isClosed_le continuous_const continuous_abs).measurableSet]
    simp [not_le.mpr hR]
  · have hvar := variance_id_gaussianReal (μ := 0) (v := v)
    have hmean : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
    have hsq : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
      rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hvar
      simpa [hmean] using hvar
    have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
      have h2 := memLp_id_gaussianReal (μ := 0) (v := v) (2 : ℝ≥0)
      simpa [sq] using h2.integrable_sq
    have hle : R ^ 2 * (gaussianReal 0 v {x : ℝ | R ≤ |x|}).toReal ≤
        ∫ x, x ^ 2 ∂(gaussianReal 0 v) := by
      have h1 := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 v)
        (Eventually.of_forall fun x : ℝ => sq_nonneg x) hint (R ^ 2)
      have heq : {x : ℝ | R ^ 2 ≤ x ^ 2} = {x : ℝ | R ≤ |x|} := by
        ext x
        simp only [mem_ofPred_eq]
        rw [← sq_abs x, sq_le_sq₀ (le_of_lt hR) (abs_nonneg x)]
      rw [heq] at h1
      exact h1
    rw [hsq] at hle
    have hfin : gaussianReal 0 v {x : ℝ | R ≤ |x|} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀' (sq_pos_of_pos hR)).mpr hle

lemma gaussianReal_small_interval_lb (m : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ≥0, 0 < h → h ≤ 1 →
      ENNReal.ofReal (c * Real.sqrt (h : ℝ)) ≤
        gaussianReal 0 h (Ioo (m * (h : ℝ) - η * (h : ℝ)) (m * (h : ℝ) + η * (h : ℝ))) := by
  let B : ℝ := (|m| + η) ^ 2 / 2
  let c : ℝ := 2 * η * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-B)
  have hc : 0 < c := by
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  refine ⟨c, hc, fun h hh hh1 => ?_⟩
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := hh
  have hh_le1 : (h : ℝ) ≤ 1 := hh1
  rw [gaussianReal_apply_eq_integral 0 hh_ne]
  apply ENNReal.ofReal_le_ofReal
  have hpdf_lb : ∀ x ∈ Ioo (m * (h : ℝ) - η * (h : ℝ)) (m * (h : ℝ) + η * (h : ℝ)),
      (Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ * Real.exp (-B) ≤ gaussianPDFReal 0 h x := by
    intro x hx
    unfold gaussianPDFReal
    simp only [sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hxabs : |x| ≤ (|m| + η) * (h : ℝ) := by
      rw [abs_le]
      constructor
      · have : -(|m| + η) * (h : ℝ) ≤ m * (h : ℝ) - η * (h : ℝ) := by
          have := neg_abs_le m
          nlinarith
        linarith [hx.1]
      · have : m * (h : ℝ) + η * (h : ℝ) ≤ (|m| + η) * (h : ℝ) := by
          have := le_abs_self m
          nlinarith
        linarith [hx.2]
    have hxsq : x ^ 2 ≤ (|m| + η) ^ 2 * (h : ℝ) ^ 2 := by
      have := (sq_le_sq₀ (abs_nonneg x) (mul_nonneg (by positivity) (le_of_lt hh_pos))).mpr hxabs
      simpa [sq_abs, mul_pow] using this
    have hdiv : x ^ 2 / (2 * (h : ℝ)) ≤ B := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (|m| + η) ^ 2 * (h : ℝ) ^ 2 ≤ (|m| + η) ^ 2 * (h : ℝ) := by
        nlinarith [sq_nonneg (|m| + η)]
      have h2 : B * (2 * (h : ℝ)) = (|m| + η) ^ 2 * (h : ℝ) := by
        dsimp [B]; ring
      linarith
    rw [neg_div]
    linarith
  have hcont : Continuous (gaussianPDFReal 0 h) := by
    unfold gaussianPDFReal; fun_prop
  have hint : IntegrableOn (gaussianPDFReal 0 h)
      (Ioo (m * (h : ℝ) - η * (h : ℝ)) (m * (h : ℝ) + η * (h : ℝ))) volume :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hconst_int : IntegrableOn
      (fun _ => (Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ * Real.exp (-B))
      (Ioo (m * (h : ℝ) - η * (h : ℝ)) (m * (h : ℝ) + η * (h : ℝ))) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hle := setIntegral_mono_on hconst_int hint measurableSet_Ioo hpdf_lb
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo] at hle
  have hlen : (m * (h : ℝ) + η * (h : ℝ)) - (m * (h : ℝ) - η * (h : ℝ)) = 2 * η * (h : ℝ) := by ring
  rw [hlen, ENNReal.toReal_ofReal (by positivity)] at hle
  have heq : 2 * η * (h : ℝ) * ((Real.sqrt (2 * Real.pi * (h : ℝ)))⁻¹ * Real.exp (-B)) =
      c * Real.sqrt (h : ℝ) := by
    dsimp [c]
    rw [Real.sqrt_mul (by positivity), mul_inv]
    have hsq : (h : ℝ) * (Real.sqrt (h : ℝ))⁻¹ = Real.sqrt (h : ℝ) := by
      have hs : Real.sqrt (h : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh_pos)
      field_simp [hs]
      exact (Real.sq_sqrt (le_of_lt hh_pos)).symm
    calc 2 * η * (h : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (h : ℝ))⁻¹ * Real.exp (-B))
        = 2 * η * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-B) * ((h : ℝ) * (Real.sqrt (h : ℝ))⁻¹) := by ring
      _ = 2 * η * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-B) * Real.sqrt (h : ℝ) := by rw [hsq]
  linarith

/-! ### Section 3: Filtration and independence of past, middle, and future increments -/

def filt {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s : {s : ℝ≥0 // s ≤ t}, MeasurableSpace.comap (W s.1) inferInstance

def future {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s : {s : ℝ≥0 // t ≤ s}, MeasurableSpace.comap (fun ω => W s.1 ω - W t ω) inferInstance

lemma filt_le {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBM P W) (t : ℝ≥0) : filt W t ≤ mΩ :=
  iSup_le fun s => (hW.1 s.1).comap_le

lemma future_le {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBM P W) (t : ℝ≥0) : future W t ≤ mΩ :=
  iSup_le fun s => ((hW.1 s.1).sub (hW.1 t)).comap_le

lemma filt_mono {Ω : Type} (W : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    filt W s ≤ filt W t :=
  iSup_le fun x => le_iSup_of_le ⟨x.1, le_trans x.2 hst⟩ le_rfl

lemma measurable_filt_eval {Ω : Type} (W : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    @Measurable Ω ℝ (filt W t) _ (W s) :=
  Measurable.mono (comap_measurable (W s)) (le_iSup_of_le ⟨s, hst⟩ le_rfl) le_rfl

lemma measurable_future_inc {Ω : Type} (W : ℝ≥0 → Ω → ℝ) {t s : ℝ≥0} (hts : t ≤ s) :
    @Measurable Ω ℝ (future W t) _ (fun ω => W s ω - W t ω) :=
  Measurable.mono (comap_measurable (fun ω => W s ω - W t ω))
    (le_iSup_of_le ⟨s, hts⟩ le_rfl) le_rfl

/-- Telescoping sum of increments along a monotone grid `u : Fin (m + 1) → ℝ≥0`. -/
lemma bm_telescope {Ω : Type} (W : ℝ≥0 → Ω → ℝ) {m : ℕ} (u : Fin (m + 1) → ℝ≥0)
    (a b : Fin (m + 1)) (hab : a ≤ b) (ω : Ω) :
    W (u b) ω - W (u a) ω =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => a.1 ≤ i.1 ∧ i.1 < b.1),
        (W (u i.succ) ω - W (u i.castSucc) ω) := by
  have hgen : ∀ d : ℕ, ∀ (a b : Fin (m + 1)), b.1 = a.1 + d →
      W (u b) ω - W (u a) ω =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => a.1 ≤ i.1 ∧ i.1 < b.1),
          (W (u i.succ) ω - W (u i.castSucc) ω) := by
    intro d
    induction d with
    | zero =>
      intro a b hba
      have hab' : b = a := Fin.ext (by omega)
      subst hab'
      have hempty : (Finset.univ.filter fun i : Fin m => b.1 ≤ i.1 ∧ i.1 < b.1) = ∅ := by
        ext i; simp
      rw [hempty, Finset.sum_empty, sub_self]
    | succ d ih =>
      intro a b hba
      let b' : Fin (m + 1) := ⟨b.1 - 1, by omega⟩
      let ib' : Fin m := ⟨b.1 - 1, by omega⟩
      have hb_eq : ib'.succ = b := Fin.ext (by simp [ib']; omega)
      have hb'_eq : ib'.castSucc = b' := Fin.ext (by simp [ib', b'])
      have hstep := ih a b' (by simp [b']; omega)
      have hfilt : (Finset.univ.filter fun i : Fin m => a.1 ≤ i.1 ∧ i.1 < b.1) =
          insert ib' (Finset.univ.filter fun i : Fin m => a.1 ≤ i.1 ∧ i.1 < b'.1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ib', b']
        omega
      have hnotmem : ib' ∉ Finset.univ.filter (fun i : Fin m => a.1 ≤ i.1 ∧ i.1 < b'.1) := by
        simp [ib', b']
      rw [hfilt, Finset.sum_insert hnotmem, ← hstep, hb_eq, hb'_eq]
      ring
  exact hgen (b.1 - a.1) a b (by omega)

lemma indep_filt_future {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (h0 : ∀ ω, W 0 ω = 0) (t : ℝ≥0) :
    Indep (filt W t) (future W t) P := by
  let filtFin : Finset {s : ℝ≥0 // s ≤ t} → MeasurableSpace Ω :=
    fun S => ⨆ s ∈ S, MeasurableSpace.comap (W s.1) inferInstance
  let futFin : Finset {s : ℝ≥0 // t ≤ s} → MeasurableSpace Ω :=
    fun T => ⨆ s ∈ T, MeasurableSpace.comap (fun ω => W s.1 ω - W t ω) inferInstance
  have hfilt_eq : filt W t = ⨆ S : Finset {s : ℝ≥0 // s ≤ t}, filtFin S := by
    apply le_antisymm
    · refine iSup_le fun s => le_iSup_of_le {s} ?_; simp [filtFin]
    · refine iSup_le fun S => iSup₂_le fun s _ => le_iSup_of_le s le_rfl
  have hfut_eq : future W t = ⨆ T : Finset {s : ℝ≥0 // t ≤ s}, futFin T := by
    apply le_antisymm
    · refine iSup_le fun s => le_iSup_of_le {s} ?_; simp [futFin]
    · refine iSup_le fun T => iSup₂_le fun s _ => le_iSup_of_le s le_rfl
  have hfilt_dir : Directed (· ≤ ·) filtFin := fun S₁ S₂ =>
    ⟨S₁ ∪ S₂, iSup₂_le fun s hs => le_iSup₂_of_le s (Finset.mem_union_left S₂ hs) le_rfl,
              iSup₂_le fun s hs => le_iSup₂_of_le s (Finset.mem_union_right S₁ hs) le_rfl⟩
  have hfut_dir : Directed (· ≤ ·) futFin := fun T₁ T₂ =>
    ⟨T₁ ∪ T₂, iSup₂_le fun s hs => le_iSup₂_of_le s (Finset.mem_union_left T₂ hs) le_rfl,
              iSup₂_le fun s hs => le_iSup₂_of_le s (Finset.mem_union_right T₁ hs) le_rfl⟩
  have hpair : ∀ (S : Finset {s : ℝ≥0 // s ≤ t}) (T : Finset {s : ℝ≥0 // t ≤ s}),
      Indep (filtFin S) (futFin T) P := by
    intro S T
    let U : Finset ℝ≥0 := insert 0 (insert t (S.image Subtype.val ∪ T.image Subtype.val))
    have hU_pos : 0 < U.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩
    let m : ℕ := U.card - 1
    have hm : m + 1 = U.card := Nat.sub_add_cancel hU_pos
    let e : Fin (m + 1) ≃o U := (Fin.castOrderIso hm).trans (U.orderIsoOfFin rfl)
    let u : Fin (m + 1) → ℝ≥0 := fun i => (e i).1
    have hu_mono : Monotone u := fun _ _ hab => e.monotone hab
    have hu_strict : StrictMono u := fun _ _ hab => e.strictMono hab
    have hu0 : u 0 = 0 := by
      have h0mem : (0 : ℝ≥0) ∈ U := Finset.mem_insert_self 0 _
      have hle : u 0 ≤ 0 := by
        obtain ⟨j, hj⟩ := e.surjective ⟨0, h0mem⟩
        have := hu_mono (Fin.zero_le j)
        simpa [u, hj] using this
      exact le_antisymm hle zero_le
    have htmem : t ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self t _)
    obtain ⟨kt, hkt⟩ := e.surjective ⟨t, htmem⟩
    have hukt : u kt = t := by simp [u, hkt]
    let Δ : Fin m → Ω → ℝ := fun i ω => W (u i.succ) ω - W (u i.castSucc) ω
    have hΔ_ind : iIndepFun Δ P := hW.2.2.2.2 m u hu_mono
    have hΔ_meas : ∀ i, Measurable (Δ i) := fun i => (hW.1 _).sub (hW.1 _)
    let I_left : Finset (Fin m) := Finset.univ.filter fun i => i.1 < kt.1
    let I_right : Finset (Fin m) := Finset.univ.filter fun i => kt.1 ≤ i.1
    have hdisj : Disjoint I_left I_right := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [I_left, I_right, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hind_lr : (fun ω (i : I_left) => Δ i.1 ω) ⟂ᵢ[P] (fun ω (i : I_right) => Δ i.1 ω) :=
      hΔ_ind.indepFun_finset I_left I_right hdisj hΔ_meas
    have hle_left : filtFin S ≤
        MeasurableSpace.comap (fun ω (i : I_left) => Δ i.1 ω) inferInstance := by
      refine iSup₂_le fun s hs => ?_
      have hsmem : s.1 ∈ U :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hs)))
      obtain ⟨ks, hks⟩ := e.surjective ⟨s.1, hsmem⟩
      have huks : u ks = s.1 := by simp [u, hks]
      have hks_le : ks ≤ kt := by
        by_contra hlt
        have := hu_strict (not_le.mp hlt)
        rw [hukt, huks] at this
        exact not_lt_of_ge s.2 this
      let F : (I_left → ℝ) → ℝ := fun v =>
        ∑ i : I_left, if i.1.1 < ks.1 then v i else 0
      have hF_meas : Measurable F := by
        refine Finset.measurable_sum _ fun i _ => ?_
        by_cases hi : i.1.1 < ks.1
        · simp [hi]; exact measurable_pi_apply i
        · simp [hi]
      have hWeq : W s.1 = F ∘ (fun ω (i : I_left) => Δ i.1 ω) := by
        ext ω
        have ht := bm_telescope W u 0 ks (Fin.zero_le ks) ω
        rw [hu0, h0 ω, sub_zero, huks] at ht
        rw [ht]
        simp only [Function.comp_apply, F]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i hi => ⟨i, by
          simp only [I_left, Finset.mem_filter, Finset.mem_univ, true_and]
          have hi2 : i.1 < ks.1 := (Finset.mem_filter.mp hi).2.2
          exact lt_of_lt_of_le hi2 hks_le⟩) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.2
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.1, by simp [hj], rfl⟩
        · intro i _; rfl
      rw [hWeq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hF_meas.comap_le
    have hle_right : futFin T ≤
        MeasurableSpace.comap (fun ω (i : I_right) => Δ i.1 ω) inferInstance := by
      refine iSup₂_le fun s hs => ?_
      have hsmem : s.1 ∈ U :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hs)))
      obtain ⟨ks, hks⟩ := e.surjective ⟨s.1, hsmem⟩
      have huks : u ks = s.1 := by simp [u, hks]
      have hkt_le : kt ≤ ks := by
        by_contra hlt
        have := hu_strict (not_le.mp hlt)
        rw [hukt, huks] at this
        exact not_lt_of_ge s.2 this
      let G : (I_right → ℝ) → ℝ := fun v =>
        ∑ i : I_right, if i.1.1 < ks.1 then v i else 0
      have hG_meas : Measurable G := by
        refine Finset.measurable_sum _ fun i _ => ?_
        by_cases hi : i.1.1 < ks.1
        · simp [hi]; exact measurable_pi_apply i
        · simp [hi]
      have hWeq : (fun ω => W s.1 ω - W t ω) = G ∘ (fun ω (i : I_right) => Δ i.1 ω) := by
        ext ω
        have ht := bm_telescope W u kt ks hkt_le ω
        rw [hukt, huks] at ht
        rw [ht]
        simp only [Function.comp_apply, G]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i hi => ⟨i, by
          simp only [I_right, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.2
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj_ge : kt.1 ≤ j.1.1 := (Finset.mem_filter.mp j.2).2
          exact ⟨j.1, by simp [hj_ge, hj], rfl⟩
        · intro i _; rfl
      rw [hWeq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hG_meas.comap_le
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_lr hle_right) hle_left
  rw [hfilt_eq, hfut_eq]
  refine indep_iSup_of_directed_le ?_ ?_ ?_ hfilt_dir
  · intro S
    refine Indep.symm (indep_iSup_of_directed_le (fun T => (hpair S T).symm) ?_ ?_ hfut_dir)
    · intro T; exact iSup₂_le fun s _ => ((hW.1 s.1).sub (hW.1 t)).comap_le
    · exact iSup₂_le fun s _ => (hW.1 s.1).comap_le
  · intro S; exact iSup₂_le fun s _ => (hW.1 s.1).comap_le
  · exact iSup_le fun T => iSup₂_le fun s _ => ((hW.1 s.1).sub (hW.1 t)).comap_le

/-- For `b ≤ c`, the middle increment `W c - W b` is independent of `filt W b ⊔ future W c`. -/
lemma indep_mid_outer {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (h0 : ∀ ω, W 0 ω = 0) {b c : ℝ≥0} (hbc : b ≤ c) :
    Indep (MeasurableSpace.comap (fun ω => W c ω - W b ω) inferInstance)
      (filt W b ⊔ future W c) P := by
  let outerFin : Finset {s : ℝ≥0 // s ≤ b} × Finset {s : ℝ≥0 // c ≤ s} → MeasurableSpace Ω :=
    fun p => (⨆ s ∈ p.1, MeasurableSpace.comap (W s.1) inferInstance) ⊔
      (⨆ s ∈ p.2, MeasurableSpace.comap (fun ω => W s.1 ω - W c ω) inferInstance)
  have houter_eq : filt W b ⊔ future W c =
      ⨆ p : Finset {s : ℝ≥0 // s ≤ b} × Finset {s : ℝ≥0 // c ≤ s}, outerFin p := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · refine iSup_le fun s => le_iSup_of_le ({s}, ∅) ?_
        simp [outerFin]
      · refine iSup_le fun s => le_iSup_of_le (∅, {s}) ?_
        simp [outerFin]
    · refine iSup_le fun p => sup_le ?_ ?_
      · refine iSup₂_le fun s _ => le_sup_of_le_left (le_iSup_of_le s le_rfl)
      · refine iSup₂_le fun s _ => le_sup_of_le_right (le_iSup_of_le s le_rfl)
  have houter_dir : Directed (· ≤ ·) outerFin := by
    intro p₁ p₂
    refine ⟨(p₁.1 ∪ p₂.1, p₁.2 ∪ p₂.2), sup_le ?_ ?_, sup_le ?_ ?_⟩
    · exact le_sup_of_le_left (iSup₂_le fun s hs => le_iSup₂_of_le s (Finset.mem_union_left _ hs) le_rfl)
    · exact le_sup_of_le_right (iSup₂_le fun s hs => le_iSup₂_of_le s (Finset.mem_union_left _ hs) le_rfl)
    · exact le_sup_of_le_left (iSup₂_le fun s hs => le_iSup₂_of_le s (Finset.mem_union_right _ hs) le_rfl)
    · exact le_sup_of_le_right (iSup₂_le fun s hs => le_iSup₂_of_le s (Finset.mem_union_right _ hs) le_rfl)
  have hpair : ∀ p : Finset {s : ℝ≥0 // s ≤ b} × Finset {s : ℝ≥0 // c ≤ s},
      Indep (MeasurableSpace.comap (fun ω => W c ω - W b ω) inferInstance) (outerFin p) P := by
    rintro ⟨S, T⟩
    let U : Finset ℝ≥0 := insert 0 (insert b (insert c (S.image Subtype.val ∪ T.image Subtype.val)))
    have hU_pos : 0 < U.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩
    let m : ℕ := U.card - 1
    have hm : m + 1 = U.card := Nat.sub_add_cancel hU_pos
    let e : Fin (m + 1) ≃o U := (Fin.castOrderIso hm).trans (U.orderIsoOfFin rfl)
    let u : Fin (m + 1) → ℝ≥0 := fun i => (e i).1
    have hu_mono : Monotone u := fun _ _ hab => e.monotone hab
    have hu_strict : StrictMono u := fun _ _ hab => e.strictMono hab
    have hu0 : u 0 = 0 := by
      obtain ⟨j, hj⟩ := e.surjective ⟨0, Finset.mem_insert_self 0 _⟩
      exact le_antisymm (by simpa [u, hj] using hu_mono (Fin.zero_le j)) zero_le
    obtain ⟨kb, hkb⟩ := e.surjective ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩
    obtain ⟨kc, hkc⟩ := e.surjective ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self c _))⟩
    have hukb : u kb = b := by simp [u, hkb]
    have hukc : u kc = c := by simp [u, hkc]
    have hkb_kc : kb ≤ kc := by
      by_contra hlt
      have := hu_strict (not_le.mp hlt)
      rw [hukb, hukc] at this
      exact not_lt_of_ge hbc this
    let Δ : Fin m → Ω → ℝ := fun i ω => W (u i.succ) ω - W (u i.castSucc) ω
    have hΔ_ind : iIndepFun Δ P := hW.2.2.2.2 m u hu_mono
    have hΔ_meas : ∀ i, Measurable (Δ i) := fun i => (hW.1 _).sub (hW.1 _)
    let I_mid : Finset (Fin m) := Finset.univ.filter fun i => kb.1 ≤ i.1 ∧ i.1 < kc.1
    let I_out : Finset (Fin m) := Finset.univ.filter fun i => i.1 < kb.1 ∨ kc.1 ≤ i.1
    have hdisj : Disjoint I_mid I_out := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [I_mid, I_out, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hind : (fun ω (i : I_mid) => Δ i.1 ω) ⟂ᵢ[P] (fun ω (i : I_out) => Δ i.1 ω) :=
      hΔ_ind.indepFun_finset I_mid I_out hdisj hΔ_meas
    have hle_mid : MeasurableSpace.comap (fun ω => W c ω - W b ω) inferInstance ≤
        MeasurableSpace.comap (fun ω (i : I_mid) => Δ i.1 ω) inferInstance := by
      let F : (I_mid → ℝ) → ℝ := fun v => ∑ i : I_mid, v i
      have hF : Measurable F := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
      have heq : (fun ω => W c ω - W b ω) = F ∘ (fun ω (i : I_mid) => Δ i.1 ω) := by
        ext ω
        have ht := bm_telescope W u kb kc hkb_kc ω
        rw [hukb, hukc] at ht
        rw [ht]
        simp only [Function.comp_apply, F, I_mid]
        exact (Finset.sum_attach _ _).symm
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hF.comap_le
    have hle_out : outerFin (S, T) ≤
        MeasurableSpace.comap (fun ω (i : I_out) => Δ i.1 ω) inferInstance := by
      refine sup_le ?_ ?_
      · refine iSup₂_le fun s hs => ?_
        have hsmem : s.1 ∈ U :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hs))))
        obtain ⟨ks, hks⟩ := e.surjective ⟨s.1, hsmem⟩
        have huks : u ks = s.1 := by simp [u, hks]
        have hks_le : ks ≤ kb := by
          by_contra hlt
          have := hu_strict (not_le.mp hlt)
          rw [hukb, huks] at this
          exact not_lt_of_ge s.2 this
        let G : (I_out → ℝ) → ℝ := fun v => ∑ i : I_out, if i.1.1 < ks.1 then v i else 0
        have hG : Measurable G := Finset.measurable_sum _ fun i _ => by
          by_cases hi : i.1.1 < ks.1
          · simp [hi]; exact measurable_pi_apply i
          · simp [hi]
        have heq : W s.1 = G ∘ (fun ω (i : I_out) => Δ i.1 ω) := by
          ext ω
          have ht := bm_telescope W u 0 ks (Fin.zero_le ks) ω
          rw [hu0, h0 ω, sub_zero, huks] at ht
          rw [ht]
          simp only [Function.comp_apply, G]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i hi => ⟨i, by
            simp only [I_out, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl (lt_of_lt_of_le (Finset.mem_filter.mp hi).2.2 hks_le)⟩) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨j.1, by simp [hj], rfl⟩
          · intro _ _; rfl
        rw [heq, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hG.comap_le
      · refine iSup₂_le fun s hs => ?_
        have hsmem : s.1 ∈ U :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hs))))
        obtain ⟨ks, hks⟩ := e.surjective ⟨s.1, hsmem⟩
        have huks : u ks = s.1 := by simp [u, hks]
        have hkc_le : kc ≤ ks := by
          by_contra hlt
          have := hu_strict (not_le.mp hlt)
          rw [hukc, huks] at this
          exact not_lt_of_ge s.2 this
        let G : (I_out → ℝ) → ℝ := fun v =>
          ∑ i : I_out, if kc.1 ≤ i.1.1 ∧ i.1.1 < ks.1 then v i else 0
        have hG : Measurable G := Finset.measurable_sum _ fun i _ => by
          by_cases hi : kc.1 ≤ i.1.1 ∧ i.1.1 < ks.1
          · simp [hi]; exact measurable_pi_apply i
          · simp [hi]
        have heq : (fun ω => W s.1 ω - W c ω) = G ∘ (fun ω (i : I_out) => Δ i.1 ω) := by
          ext ω
          have ht := bm_telescope W u kc ks hkc_le ω
          rw [hukc, huks] at ht
          rw [ht]
          simp only [Function.comp_apply, G]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i hi => ⟨i, by
            simp only [I_out, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨j.1, by simp [hj], rfl⟩
          · intro _ _; rfl
        rw [heq, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hG.comap_le
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hle_out) hle_mid
  rw [houter_eq]
  refine Indep.symm (indep_iSup_of_directed_le (fun p => (hpair p).symm) ?_ ?_ houter_dir)
  · intro p
    exact sup_le (iSup₂_le fun s _ => (hW.1 s.1).comap_le)
      (iSup₂_le fun s _ => ((hW.1 s.1).sub (hW.1 c)).comap_le)
  · exact ((hW.1 c).sub (hW.1 b)).comap_le

/-! ### Section 4: Almost sure Brownian path properties -/

/-- Helper: if `μ s ≤ ENNReal.ofReal ε` for every real `ε > 0`, then `μ s = 0`. -/
lemma eq_zero_of_le_ofReal {μ : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → μ ≤ ENNReal.ofReal ε) : μ = 0 := by
  refine le_antisymm ?_ zero_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  by_cases htop : ε = ⊤
  · subst htop; exact le_top
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
    calc μ ≤ ENNReal.ofReal ε.toReal := h ε.toReal hpos
      _ = ε := ENNReal.ofReal_toReal htop

/-- Helper: for independent pairs `(Δ (2k), Δ (2k+1))`, the probability that all `M` pairs
avoid a measurable event of probability `p` is `(1 - p)^M` (here we just prove the product bound). -/
lemma iIndepFun_pair_iInter_eq_prod {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} {Δ : Fin (2 * M) → Ω → ℝ}
    (hΔ : iIndepFun Δ P) (hmeas : ∀ i, Measurable (Δ i))
    (S : Fin M → Set (ℝ × ℝ)) (hS : ∀ k, MeasurableSet (S k)) :
    P (⋂ k : Fin M, {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ S k}) =
      ∏ k : Fin M, P {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ S k} := by
  have hgen : ∀ n : ℕ, (hn : n ≤ M) →
      P (⋂ k : Fin M, if k.1 < n then
          {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ S k} else univ) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin M => k.1 < n),
          P {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ S k} := by
    intro n
    induction n with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter fun k : Fin M => k.1 < 0) = ∅ := by ext k; simp
      rw [hemp, Finset.prod_empty]
      have huniv : (⋂ k : Fin M, if k.1 < 0 then
          {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ S k} else univ) = univ := by
        ext ω; simp
      rw [huniv, measure_univ]
    | succ n ih =>
      intro hn
      let kn : Fin M := ⟨n, hn⟩
      let E_prev : Set Ω := ⋂ k : Fin M, if k.1 < n then
          {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ S k} else univ
      let E_cur : Set Ω := {ω | (Δ ⟨2 * n, by omega⟩ ω, Δ ⟨2 * n + 1, by omega⟩ ω) ∈ S kn}
      have hinter : (⋂ k : Fin M, if k.1 < n + 1 then
          {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ S k} else univ) =
          E_prev ∩ E_cur := by
        ext ω
        simp only [E_prev, E_cur, mem_inter_iff, mem_iInter]
        constructor
        · intro h
          refine ⟨fun k => ?_, ?_⟩
          · by_cases hk : k.1 < n
            · simp only [hk, ↓reduceIte]; simpa [Nat.lt_succ_of_lt hk] using h k
            · simp [hk]
          · simpa [kn] using h kn
        · rintro ⟨h1, h2⟩ k
          by_cases hk : k.1 < n + 1
          · simp only [hk, ↓reduceIte]
            by_cases hk' : k.1 < n
            · simpa [hk'] using h1 k
            · have hkeq : k = kn := Fin.ext (by simp [kn]; omega)
              subst hkeq; exact h2
          · simp [hk]
      let I_prev : Finset (Fin (2 * M)) := Finset.univ.filter fun i => i.1 < 2 * n
      let I_cur : Finset (Fin (2 * M)) := Finset.univ.filter fun i => 2 * n ≤ i.1 ∧ i.1 < 2 * n + 2
      have hdisj : Disjoint I_prev I_cur := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [I_prev, I_cur, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hind := hΔ.indepFun_finset I_prev I_cur hdisj hmeas
      have hE_prev_meas : MeasurableSet[MeasurableSpace.comap (fun ω (i : I_prev) => Δ i.1 ω) inferInstance] E_prev := by
        refine MeasurableSet.iInter fun k => ?_
        by_cases hk : k.1 < n
        · simp only [hk, ↓reduceIte]
          let i0 : I_prev := ⟨⟨2 * k.1, by omega⟩, by simp [I_prev]; omega⟩
          let i1 : I_prev := ⟨⟨2 * k.1 + 1, by omega⟩, by simp [I_prev]; omega⟩
          refine ⟨(fun v : I_prev → ℝ => (v i0, v i1)) ⁻¹' S k, ?_, rfl⟩
          exact (hS k).preimage ((measurable_pi_apply i0).prodMk (measurable_pi_apply i1))
        · simp [hk]
      have hE_cur_meas : MeasurableSet[MeasurableSpace.comap (fun ω (i : I_cur) => Δ i.1 ω) inferInstance] E_cur := by
        let i0 : I_cur := ⟨⟨2 * n, by omega⟩, by simp [I_cur]⟩
        let i1 : I_cur := ⟨⟨2 * n + 1, by omega⟩, by simp [I_cur]⟩
        refine ⟨(fun v : I_cur → ℝ => (v i0, v i1)) ⁻¹' S kn, ?_, rfl⟩
        exact (hS kn).preimage ((measurable_pi_apply i0).prodMk (measurable_pi_apply i1))
      rw [hinter, (Indep_iff _ _ _).mp hind E_prev E_cur hE_prev_meas hE_cur_meas, ih (Nat.le_of_succ_le hn)]
      have hfilt : (Finset.univ.filter fun k : Fin M => k.1 < n + 1) =
          insert kn (Finset.univ.filter fun k : Fin M => k.1 < n) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kn]; omega
      have hnotmem : kn ∉ Finset.univ.filter (fun k : Fin M => k.1 < n) := by simp [kn]
      rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
  have hM := hgen M le_rfl
  have hall : (Finset.univ.filter fun k : Fin M => k.1 < M) = Finset.univ := by
    ext k; simp [k.2]
  have hinter : (⋂ k : Fin M, if k.1 < M then
      {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ S k} else univ) =
      ⋂ k : Fin M, {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ S k} := by
    ext ω; simp [Fin.is_lt]
  rw [hall, hinter] at hM
  exact hM

lemma ae_unbounded_above {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) :
    ∀ᵐ ω ∂P, ∀ M : ℕ, ∃ t : ℝ≥0, (M : ℝ) < W t ω := by
  rw [ae_all_iff]
  intro M
  have hzero : P {ω | ∀ t : ℝ≥0, W t ω ≤ (M : ℝ)} = 0 := by
    refine eq_zero_of_le_ofReal fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (3 / 4 : ℝ) < 1 by norm_num)
    let N' : ℕ := max N 1
    have hN'_pos : 0 < N' := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
    have hN'_pow : ((3 / 4 : ℝ) ^ N') < ε / 2 :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N 1)) hN
    have hstep : ∀ (t : ℝ≥0), ∃ (R : ℝ) (t' : ℝ≥0), t < t' ∧
        P {ω | W t ω < -R} ≤ ENNReal.ofReal (ε / (2 * (N' : ℝ))) ∧
        P {ω | W t' ω - W t ω ≤ (M : ℝ) + R} ≤ 3 / 4 := by
      intro t
      have htend : Tendsto (fun k : ℕ => P {ω | W t ω < -(k : ℝ)}) atTop
          (𝓝 (P (⋂ k : ℕ, {ω | W t ω < -(k : ℝ)}))) := by
        apply tendsto_measure_iInter_atTop
        · intro k
          exact (measurableSet_lt (hW.1 t) measurable_const).nullMeasurableSet
        · intro a b hab ω hω
          simp only [mem_ofPred_eq] at hω ⊢
          have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
          linarith
        · exact ⟨0, measure_ne_top P _⟩
      have hemp : (⋂ k : ℕ, {ω | W t ω < -(k : ℝ)}) = ∅ := by
        ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
        obtain ⟨k, hk⟩ := exists_nat_ge (-W t ω)
        exact ⟨k, by linarith⟩
      rw [hemp, measure_empty] at htend
      have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (2 * (N' : ℝ))) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 _ hpos_e)
      obtain ⟨v₀, hv₀_pos, hv₀⟩ := gaussianReal_Iic_le_three_quarters ((M : ℝ) + (k : ℝ))
      refine ⟨(k : ℝ), t + v₀, lt_add_of_pos_right t hv₀_pos, le_of_lt (hk k le_rfl), ?_⟩
      have hmap := hW.2.2.2.1 t (t + v₀) (le_add_right le_rfl)
      have hsub : t + v₀ - t = v₀ := by ext; simp
      rw [hsub] at hmap
      have h1 : P {ω | W (t + v₀) ω - W t ω ≤ (M : ℝ) + (k : ℝ)} =
          gaussianReal 0 v₀ (Iic ((M : ℝ) + (k : ℝ))) := by
        have hm : Measurable (fun ω => W (t + v₀) ω - W t ω) := (hW.1 (t + v₀)).sub (hW.1 t)
        rw [← hmap, Measure.map_apply hm measurableSet_Iic]
        rfl
      rw [h1]
      exact hv₀ v₀ le_rfl
    choose Rfun Tfun hT_lt hB_bound hA_bound using hstep
    let Tseq : ℕ → ℝ≥0 := fun k => Nat.rec 0 (fun _ t => Tfun t) k
    have hT_mono : Monotone Tseq := monotone_nat_of_le_succ fun k => le_of_lt (hT_lt (Tseq k))
    let B : Fin N' → Set Ω := fun k => {ω | W (Tseq k.1) ω < -Rfun (Tseq k.1)}
    let A : Fin N' → Set Ω := fun k =>
      {ω | W (Tseq (k.1 + 1)) ω - W (Tseq k.1) ω ≤ (M : ℝ) + Rfun (Tseq k.1)}
    have hcover : {ω | ∀ t : ℝ≥0, W t ω ≤ (M : ℝ)} ⊆ (⋃ k : Fin N', B k) ∪ (⋂ k : Fin N', A k) := by
      intro ω hω
      by_cases hB : ∃ k : Fin N', ω ∈ B k
      · exact Or.inl (mem_iUnion.mpr hB)
      · right
        rw [mem_iInter]
        intro k
        have hnotB : -Rfun (Tseq k.1) ≤ W (Tseq k.1) ω := not_lt.mp fun h => hB ⟨k, h⟩
        have hM := hω (Tseq (k.1 + 1))
        simp only [A, mem_ofPred_eq]
        linarith
    have hB_le : P (⋃ k : Fin N', B k) ≤ ENNReal.ofReal (ε / 2) := by
      calc P (⋃ k : Fin N', B k)
          ≤ ∑ k : Fin N', P (B k) := measure_iUnion_fintype_le P B
        _ ≤ ∑ _k : Fin N', ENNReal.ofReal (ε / (2 * (N' : ℝ))) :=
            Finset.sum_le_sum fun k _ => hB_bound (Tseq k.1)
        _ = (N' : ℝ≥0∞) * ENNReal.ofReal (ε / (2 * (N' : ℝ))) := by simp
        _ = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N')]
            congr 1
            have hN'0 : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN'_pos)
            field_simp [hN'0]
    have hA_ind : iIndepFun (fun (k : Fin N') (ω : Ω) =>
        W (Tseq (k.1 + 1)) ω - W (Tseq k.1) ω) P := by
      let u : Fin (N' + 1) → ℝ≥0 := fun i => Tseq i.1
      have hu : Monotone u := fun _ _ hab => hT_mono hab
      simpa [u] using hW.2.2.2.2 N' u hu
    have hA_prod : P (⋂ k : Fin N', A k) = ∏ k : Fin N', P (A k) := by
      have hA_meas : ∀ k : Fin N', Measurable (fun ω => W (Tseq (k.1 + 1)) ω - W (Tseq k.1) ω) :=
        fun k => (hW.1 _).sub (hW.1 _)
      have hgen : ∀ n : ℕ, (hn : n ≤ N') →
          P (⋂ k : Fin N', if k.1 < n then A k else univ) =
            ∏ k ∈ Finset.univ.filter (fun k : Fin N' => k.1 < n), P (A k) := by
        intro n
        induction n with
        | zero =>
          intro _
          have hemp : (Finset.univ.filter fun k : Fin N' => k.1 < 0) = ∅ := by ext k; simp
          have huniv : (⋂ k : Fin N', if k.1 < 0 then A k else univ) = univ := by ext ω; simp
          rw [hemp, Finset.prod_empty, huniv, measure_univ]
        | succ n ih =>
          intro hn
          let kn : Fin N' := ⟨n, hn⟩
          let Ep : Set Ω := ⋂ k : Fin N', if k.1 < n then A k else univ
          have hinter : (⋂ k : Fin N', if k.1 < n + 1 then A k else univ) = Ep ∩ A kn := by
            ext ω; simp only [Ep, mem_inter_iff, mem_iInter]
            constructor
            · intro h; refine ⟨fun k => ?_, by simpa [kn] using h kn⟩
              by_cases hk : k.1 < n
              · simp only [hk, ↓reduceIte]; simpa [Nat.lt_succ_of_lt hk] using h k
              · simp [hk]
            · rintro ⟨h1, h2⟩ k
              by_cases hk : k.1 < n + 1
              · simp only [hk, ↓reduceIte]
                by_cases hk' : k.1 < n
                · simpa [hk'] using h1 k
                · have : k = kn := Fin.ext (by simp [kn]; omega)
                  subst this; exact h2
              · simp [hk]
          let Ip : Finset (Fin N') := Finset.univ.filter fun i => i.1 < n
          let Ic : Finset (Fin N') := {kn}
          have hd : Disjoint Ip Ic := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            simp only [Ip, Ic, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, kn] at hi1 hi2; omega
          have hind := hA_ind.indepFun_finset Ip Ic hd hA_meas
          have hEp_m : MeasurableSet[MeasurableSpace.comap
              (fun ω (i : Ip) => W (Tseq (i.1.1 + 1)) ω - W (Tseq i.1.1) ω) inferInstance] Ep := by
            refine MeasurableSet.iInter fun k => ?_
            by_cases hk : k.1 < n
            · simp only [hk, ↓reduceIte]
              let ik : Ip := ⟨k, by simp [Ip, hk]⟩
              refine ⟨(fun v : Ip → ℝ => v ik) ⁻¹' Iic ((M : ℝ) + Rfun (Tseq k.1)),
                measurableSet_Iic.preimage (measurable_pi_apply ik), rfl⟩
            · simp [hk]
          have hAc_m : MeasurableSet[MeasurableSpace.comap
              (fun ω (i : Ic) => W (Tseq (i.1.1 + 1)) ω - W (Tseq i.1.1) ω) inferInstance] (A kn) := by
            let ik : Ic := ⟨kn, Finset.mem_singleton_self kn⟩
            exact ⟨(fun v : Ic → ℝ => v ik) ⁻¹' Iic ((M : ℝ) + Rfun (Tseq kn.1)),
              measurableSet_Iic.preimage (measurable_pi_apply ik), rfl⟩
          rw [hinter, (Indep_iff _ _ _).mp hind Ep (A kn) hEp_m hAc_m, ih (Nat.le_of_succ_le hn)]
          have hfilt : (Finset.univ.filter fun k : Fin N' => k.1 < n + 1) =
              insert kn (Finset.univ.filter fun k : Fin N' => k.1 < n) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, kn]; omega
          have hnm : kn ∉ Finset.univ.filter (fun k : Fin N' => k.1 < n) := by simp [kn]
          rw [hfilt, Finset.prod_insert hnm, mul_comm]
      have hM := hgen N' le_rfl
      have hall : (Finset.univ.filter fun k : Fin N' => k.1 < N') = Finset.univ := by ext k; simp
      have hinter : (⋂ k : Fin N', if k.1 < N' then A k else univ) = ⋂ k : Fin N', A k := by
        ext ω; simp [Fin.is_lt]
      rw [hall, hinter] at hM; exact hM
    have hA_le : P (⋂ k : Fin N', A k) ≤ ENNReal.ofReal (ε / 2) := by
      rw [hA_prod]
      calc ∏ k : Fin N', P (A k)
          ≤ ∏ _k : Fin N', (3 / 4 : ℝ≥0∞) :=
            Finset.prod_le_prod' fun k _ => hA_bound (Tseq k.1)
        _ = (3 / 4 : ℝ≥0∞) ^ N' := by simp
        _ = ENNReal.ofReal ((3 / 4 : ℝ) ^ N') := by
            rw [ENNReal.ofReal_pow (by norm_num)]
            congr 1
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal (le_of_lt hN'_pow)
    calc P {ω | ∀ t : ℝ≥0, W t ω ≤ (M : ℝ)}
        ≤ P ((⋃ k : Fin N', B k) ∪ (⋂ k : Fin N', A k)) := measure_mono hcover
      _ ≤ P (⋃ k : Fin N', B k) + P (⋂ k : Fin N', A k) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hB_le hA_le
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  rw [ae_iff]
  convert hzero using 2
  ext ω
  simp only [mem_ofPred_eq, not_exists, not_lt]

lemma ae_unbounded_below {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) :
    ∀ᵐ ω ∂P, ∀ M : ℕ, ∃ t : ℝ≥0, W t ω < -(M : ℝ) := by
  filter_upwards [ae_unbounded_above (isBM_neg hW)] with ω hω M
  obtain ⟨t, ht⟩ := hω M
  exact ⟨t, by linarith⟩

lemma ae_noFlat {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a < b → ¬ ∀ t ∈ Icc a b, W t ω = W a ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ (q₁ q₂ : ℚ), (0 : ℚ) ≤ q₁ → q₁ < q₂ →
      W (Real.toNNReal q₁) ω ≠ W (Real.toNNReal q₂) ω := by
    rw [ae_all_iff]; intro q₁
    rw [ae_all_iff]; intro q₂
    rw [ae_iff]
    by_cases hq : (0 : ℚ) ≤ q₁ ∧ q₁ < q₂
    · rcases hq with ⟨hq1, hq12⟩
      let s : ℝ≥0 := Real.toNNReal q₁
      let t : ℝ≥0 := Real.toNNReal q₂
      have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1
      have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans hq1_r (by exact_mod_cast le_of_lt hq12)
      have hst : s < t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq1_r, Real.coe_toNNReal _ hq2_r]
        exact_mod_cast hq12
      have hv : t - s ≠ 0 := ne_of_gt (tsub_pos_of_lt hst)
      have heq : {ω | ¬ ((0 : ℚ) ≤ q₁ → q₁ < q₂ → W s ω ≠ W t ω)} =
          (fun ω => W t ω - W s ω) ⁻¹' {0} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        constructor
        · intro h
          have he : W s ω = W t ω := by
            by_contra hne; exact h (fun _ _ => hne)
          linarith
        · intro h hab'
          exact hab' hq1 hq12 (by linarith)
      rw [heq]
      have hmap := hW.2.2.2.1 s t (le_of_lt hst)
      have hmeas : Measurable (fun ω => W t ω - W s ω) := (hW.1 t).sub (hW.1 s)
      rw [← Measure.map_apply hmeas (measurableSet_singleton 0), hmap]
      exact gaussianReal_singleton_zero 0 hv 0
    · have hempty : {ω | ¬ ((0 : ℚ) ≤ q₁ → q₁ < q₂ →
          W (Real.toNNReal q₁) ω ≠ W (Real.toNNReal q₂) ω)} = ∅ := by
        ext ω; simp; tauto
      rw [hempty, measure_empty]
  filter_upwards [hrat] with ω hω a b hab hflat
  obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hab)
  obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn hq1b
  have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := le_trans a.2 (le_of_lt hq1a)
  have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans hq1_r (le_of_lt hq2a)
  have hq1_nn : (0 : ℚ) ≤ q₁ := by exact_mod_cast hq1_r
  have hq12 : q₁ < q₂ := by exact_mod_cast hq2a
  have hmem1 : Real.toNNReal q₁ ∈ Icc a b := by
    constructor
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r]; exact le_of_lt hq1a
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r]; exact le_of_lt hq1b
  have hmem2 : Real.toNNReal q₂ ∈ Icc a b := by
    constructor
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq2_r]; exact le_of_lt (lt_trans hq1a hq2a)
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq2_r]; exact le_of_lt hq2b
  exact hω q₁ q₂ hq1_nn hq12 ((hflat _ hmem1).trans (hflat _ hmem2).symm)

/-- Almost surely, every nondegenerate interval `(a, b)` contains an interior local maximum
(in fact, `u < t < v` in `[a, b]` with `t` maximizing `W` on `[u, v]`). -/
lemma ae_denseLocalMax {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a < b →
      ∃ (u t v : ℝ≥0), a ≤ u ∧ u < t ∧ t < v ∧ v ≤ b ∧ ∀ s ∈ Icc u v, W s ω ≤ W t ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ (q₁ q₂ : ℚ), (0 : ℚ) ≤ q₁ → q₁ < q₂ →
      ∃ (u m v : ℝ≥0), Real.toNNReal q₁ ≤ u ∧ u < m ∧ m < v ∧ v ≤ Real.toNNReal q₂ ∧
        W u ω < W m ω ∧ W v ω < W m ω := by
    rw [ae_all_iff]; intro q₁
    rw [ae_all_iff]; intro q₂
    rw [ae_iff]
    by_cases hq : (0 : ℚ) ≤ q₁ ∧ q₁ < q₂
    · rcases hq with ⟨hq1, hq12⟩
      let a : ℝ≥0 := Real.toNNReal q₁
      let b : ℝ≥0 := Real.toNNReal q₂
      have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1
      have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans hq1_r (by exact_mod_cast le_of_lt hq12)
      have hab : a < b := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq1_r, Real.coe_toNNReal _ hq2_r]
        exact_mod_cast hq12
      let E : Set Ω := {ω | ¬ ∃ (u m v : ℝ≥0), a ≤ u ∧ u < m ∧ m < v ∧ v ≤ b ∧
        W u ω < W m ω ∧ W v ω < W m ω}
      have heq : {ω | ¬ ((0 : ℚ) ≤ q₁ → q₁ < q₂ →
          ∃ (u m v : ℝ≥0), a ≤ u ∧ u < m ∧ m < v ∧ v ≤ b ∧
            W u ω < W m ω ∧ W v ω < W m ω)} = E := by
        ext ω; simp [E, hq1, hq12]
      rw [heq]
      refine eq_zero_of_le_ofReal fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (3 / 4 : ℝ) < 1 by norm_num)
      let M : ℕ := max N 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
      have hM_pow : (3 / 4 : ℝ) ^ M < ε :=
        lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N 1)) hN
      let h : ℝ≥0 := (b - a) / (2 * M : ℝ≥0)
      have hh_pos : 0 < h := div_pos (tsub_pos_of_lt hab) (by positivity)
      let grid : Fin (2 * M + 1) → ℝ≥0 := fun i => a + (i.1 : ℝ≥0) * h
      have hgrid_mono : Monotone grid := fun _ _ hij =>
        add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) a
      have hgrid_strict : StrictMono grid := fun _ _ hij =>
        add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh_pos) a
      have hgrid_end : grid ⟨2 * M, Nat.lt_succ_self _⟩ = b := by
        ext
        have hM0 : (2 * M : ℝ) ≠ 0 := by positivity
        simp only [grid, h, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
          NNReal.coe_sub (le_of_lt hab), NNReal.coe_ofNat, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hM0]; ring
      let Δ : Fin (2 * M) → Ω → ℝ := fun i ω => W (grid i.succ) ω - W (grid i.castSucc) ω
      have hΔ_ind : iIndepFun Δ P := hW.2.2.2.2 (2 * M) grid hgrid_mono
      have hΔ_meas : ∀ i, Measurable (Δ i) := fun i => (hW.1 _).sub (hW.1 _)
      let Sbad : Set (ℝ × ℝ) := (Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ))ᶜ
      have hSbad : MeasurableSet Sbad := (measurableSet_Ioi.prod measurableSet_Iio).compl
      have hsub : E ⊆ ⋂ k : Fin M,
          {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ Sbad} := by
        intro ω hω
        rw [mem_iInter]
        intro k
        simp only [Sbad, mem_ofPred_eq, mem_compl_iff, mem_prod, mem_Ioi, mem_Iio, not_and]
        intro h1 h2
        apply hω
        let i0 : Fin (2 * M + 1) := ⟨2 * k.1, by omega⟩
        let i1 : Fin (2 * M + 1) := ⟨2 * k.1 + 1, by omega⟩
        let i2 : Fin (2 * M + 1) := ⟨2 * k.1 + 2, by omega⟩
        refine ⟨grid i0, grid i1, grid i2, ?_, hgrid_strict (by simp [i0, i1]),
          hgrid_strict (by simp [i1, i2]), ?_, ?_, ?_⟩
        · exact le_add_right le_rfl
        · rw [← hgrid_end]; exact hgrid_mono (by simp [i2]; omega)
        · have : W (grid i1) ω - W (grid i0) ω = Δ ⟨2 * k.1, by omega⟩ ω := rfl
          linarith
        · have : W (grid i2) ω - W (grid i1) ω = Δ ⟨2 * k.1 + 1, by omega⟩ ω := rfl
          linarith
      have hprod := iIndepFun_pair_iInter_eq_prod hΔ_ind hΔ_meas (fun _ => Sbad) (fun _ => hSbad)
      have hpair_le : ∀ k : Fin M,
          P {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ Sbad} = 3 / 4 := by
        intro k
        let j0 : Fin (2 * M) := ⟨2 * k.1, by omega⟩
        let j1 : Fin (2 * M) := ⟨2 * k.1 + 1, by omega⟩
        have hne : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
        have hind01 : Δ j0 ⟂ᵢ[P] Δ j1 := hΔ_ind.indepFun hne
        have hgood : P {ω | Δ j0 ω ∈ Ioi 0 ∧ Δ j1 ω ∈ Iio 0} = 1 / 4 := by
          have h1 := hind01.measure_inter_preimage_eq_mul (Ioi 0) (Iio 0)
            measurableSet_Ioi measurableSet_Iio
          have hstep_sub : ∀ j : Fin (2 * M), grid j.succ - grid j.castSucc = h := by
            intro j; ext
            rw [NNReal.coe_sub (hgrid_mono (Fin.castSucc_le_succ j))]
            simp [grid]
            ring
          have hp0 : P (Δ j0 ⁻¹' Ioi 0) = 1 / 2 := by
            rw [← Measure.map_apply (hΔ_meas j0) measurableSet_Ioi,
              hW.2.2.2.1 _ _ (hgrid_mono (Fin.castSucc_le_succ j0)), hstep_sub j0]
            exact gaussianReal_Ioi_eq_half (ne_of_gt hh_pos)
          have hp1 : P (Δ j1 ⁻¹' Iio 0) = 1 / 2 := by
            rw [← Measure.map_apply (hΔ_meas j1) measurableSet_Iio,
              hW.2.2.2.1 _ _ (hgrid_mono (Fin.castSucc_le_succ j1)), hstep_sub j1]
            exact gaussianReal_Iio_eq_half (ne_of_gt hh_pos)
          have heq' : {ω | Δ j0 ω ∈ Ioi 0 ∧ Δ j1 ω ∈ Iio 0} = Δ j0 ⁻¹' Ioi 0 ∩ Δ j1 ⁻¹' Iio 0 := rfl
          rw [heq', h1, hp0, hp1]
          have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          have h14' : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          rw [h12, h14', ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        have hcompl : {ω | (Δ j0 ω, Δ j1 ω) ∈ Sbad} = {ω | Δ j0 ω ∈ Ioi 0 ∧ Δ j1 ω ∈ Iio 0}ᶜ := by
          ext ω; simp [Sbad]
        have hgood_meas : MeasurableSet {ω | Δ j0 ω ∈ Ioi 0 ∧ Δ j1 ω ∈ Iio 0} :=
          (measurableSet_Ioi.preimage (hΔ_meas j0)).inter (measurableSet_Iio.preimage (hΔ_meas j1))
        rw [hcompl, prob_compl_eq_one_sub hgood_meas, hgood]
        have h14 : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
          have h2 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          have h3 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          rw [h2, h3, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
            ← ENNReal.ofReal_sub _ (by norm_num)]
          norm_num
        exact h14
      calc P E
          ≤ P (⋂ k : Fin M, {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ Sbad}) :=
            measure_mono hsub
        _ = ∏ k : Fin M, P {ω | (Δ ⟨2 * k.1, by omega⟩ ω, Δ ⟨2 * k.1 + 1, by omega⟩ ω) ∈ Sbad} :=
            hprod
        _ = (3 / 4 : ℝ≥0∞) ^ M := by simp [hpair_le]
        _ = ENNReal.ofReal ((3 / 4 : ℝ) ^ M) := by
            rw [ENNReal.ofReal_pow (by norm_num)]
            congr 1; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (le_of_lt hM_pow)
    · have hempty : {ω | ¬ ((0 : ℚ) ≤ q₁ → q₁ < q₂ →
          ∃ (u m v : ℝ≥0), Real.toNNReal q₁ ≤ u ∧ u < m ∧ m < v ∧ v ≤ Real.toNNReal q₂ ∧
            W u ω < W m ω ∧ W v ω < W m ω)} = ∅ := by
        ext ω; simp; tauto
      rw [hempty, measure_empty]
  filter_upwards [hrat] with ω hω a b hab
  obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hab)
  obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn hq1b
  have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := le_trans a.2 (le_of_lt hq1a)
  have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans hq1_r (le_of_lt hq2a)
  have hq1_nn : (0 : ℚ) ≤ q₁ := by exact_mod_cast hq1_r
  have hq12 : q₁ < q₂ := by exact_mod_cast hq2a
  obtain ⟨u, m, v, hau, hum, hmv, hvb, hWu, hWv⟩ := hω q₁ q₂ hq1_nn hq12
  have ha_le_u : a ≤ u := le_trans (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r]; exact le_of_lt hq1a) hau
  have hv_le_b : v ≤ b := le_trans hvb (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq2_r]; exact le_of_lt hq2b)
  have hne : (Icc u v).Nonempty := ⟨m, le_of_lt hum, le_of_lt hmv⟩
  obtain ⟨t, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn hne (hW.2.2.1 ω).continuousOn
  have htu : u < t := by
    rcases eq_or_lt_of_le ht_mem.1 with rfl | h
    · exact absurd (ht_max ⟨le_of_lt hum, le_of_lt hmv⟩) (not_le.mpr hWu)
    · exact h
  have htv : t < v := by
    rcases eq_or_lt_of_le ht_mem.2 with rfl | h
    · exact absurd (ht_max ⟨le_of_lt hum, le_of_lt hmv⟩) (not_le.mpr hWv)
    · exact h
  exact ⟨u, t, v, ha_le_u, htu, htv, hv_le_b, fun s hs => ht_max hs⟩

/-- Continuous function `sSup` on `[a, b]` equals countable `sSup` over `{a, b} ∪ (ℚ ∩ [a, b])`. -/
lemma sSup_Icc_eq_iSup_rat (g : ℝ≥0 → ℝ) (hg : Continuous g) {a b : ℝ≥0} (hab : a ≤ b) :
    sSup (g '' Icc a b) =
      ⨆ (q : {q : ℚ // a ≤ Real.toNNReal q ∧ Real.toNNReal q ≤ b} ⊕ Fin 2),
        match q with
        | Sum.inl r => g (Real.toNNReal r.1)
        | Sum.inr 0 => g a
        | Sum.inr 1 => g b := by
  let S : Set ℝ≥0 := {t | t ∈ Icc a b ∧ (t = a ∨ t = b ∨ ∃ q : ℚ, t = Real.toNNReal q)}
  have hbdd : BddAbove (g '' Icc a b) := (isCompact_Icc.image hg).bddAbove
  have hne : (g '' Icc a b).Nonempty := ⟨g a, a, ⟨le_rfl, hab⟩, rfl⟩
  let f : ({q : ℚ // a ≤ Real.toNNReal q ∧ Real.toNNReal q ≤ b} ⊕ Fin 2) → ℝ := fun q =>
    match q with
    | Sum.inl r => g (Real.toNNReal r.1)
    | Sum.inr 0 => g a
    | Sum.inr 1 => g b
  have hfbdd : BddAbove (range f) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨q, rfl⟩
    cases q with
    | inl r => exact hM ⟨Real.toNNReal r.1, r.2, rfl⟩
    | inr i =>
      fin_cases i
      · exact hM ⟨a, ⟨le_rfl, hab⟩, rfl⟩
      · exact hM ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    by_cases hta : t = a
    · subst hta; exact le_ciSup hfbdd (Sum.inr 0)
    · by_cases htb : t = b
      · subst htb; exact le_ciSup hfbdd (Sum.inr 1)
      · have hlt_a : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
        have hlt_b : t < b := lt_of_le_of_ne ht.2 htb
        -- Approximate t by rationals in (a, b)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hg.continuousAt ε hε
        let lo : ℝ := max (a : ℝ) ((t : ℝ) - δ / 2)
        let hi : ℝ := min (b : ℝ) ((t : ℝ) + δ / 2)
        have hlohi : lo < hi := by
          simp only [lo, hi, max_lt_iff, lt_min_iff]
          exact ⟨⟨NNReal.coe_lt_coe.mpr (lt_trans hlt_a hlt_b), by linarith⟩,
                 ⟨by linarith [NNReal.coe_lt_coe.mpr hlt_b], by linarith⟩⟩
        obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlohi
        have hq_r : (0 : ℝ) ≤ (q : ℝ) := le_trans a.2 (le_trans (le_max_left _ _) (le_of_lt hqlo))
        have hqa : a ≤ Real.toNNReal q := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
          exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hqlo)
        have hqb : Real.toNNReal q ≤ b := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
          exact le_of_lt (lt_of_lt_of_le hqhi (min_le_left _ _))
        have hdist : dist (Real.toNNReal q) t < δ := by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_r, abs_lt]
          have h1 : (t : ℝ) - δ / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqlo
          have h2 : (q : ℝ) < (t : ℝ) + δ / 2 := lt_of_lt_of_le hqhi (min_le_right _ _)
          constructor <;> linarith
        have hgd : |g (Real.toNNReal q) - g t| < ε := by
          simpa [Real.dist_eq] using hcont hdist
        have hle : g (Real.toNNReal q) ≤ ⨆ x, f x :=
          le_ciSup hfbdd (Sum.inl ⟨q, hqa, hqb⟩)
        linarith [(abs_lt.mp hgd).1]
  · refine ciSup_le fun q => ?_
    cases q with
    | inl r => exact le_csSup hbdd ⟨Real.toNNReal r.1, r.2, rfl⟩
    | inr i =>
      fin_cases i
      · exact le_csSup hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩
      · exact le_csSup hbdd ⟨b, ⟨hab, le_rfl⟩, rfl⟩

/-- Almost surely, disjoint rational closed intervals have distinct maxima of `W`. -/
lemma ae_distinct_Icc_max {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (h0 : ∀ ω, W 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ (q₁ q₂ q₃ q₄ : ℚ), (0 : ℚ) ≤ q₁ → q₁ ≤ q₂ → q₂ < q₃ → q₃ ≤ q₄ →
      sSup ((fun t => W t ω) '' Icc (Real.toNNReal q₁) (Real.toNNReal q₂)) ≠
      sSup ((fun t => W t ω) '' Icc (Real.toNNReal q₃) (Real.toNNReal q₄)) := by
  rw [ae_all_iff]; intro q₁
  rw [ae_all_iff]; intro q₂
  rw [ae_all_iff]; intro q₃
  rw [ae_all_iff]; intro q₄
  rw [ae_iff]
  by_cases hq : (0 : ℚ) ≤ q₁ ∧ q₁ ≤ q₂ ∧ q₂ < q₃ ∧ q₃ ≤ q₄
  · rcases hq with ⟨hq1, hq12, hq23, hq34⟩
    let a : ℝ≥0 := Real.toNNReal q₁
    let b : ℝ≥0 := Real.toNNReal q₂
    let c : ℝ≥0 := Real.toNNReal q₃
    let d : ℝ≥0 := Real.toNNReal q₄
    have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1
    have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans hq1_r (by exact_mod_cast hq12)
    have hq3_r : (0 : ℝ) ≤ (q₃ : ℝ) := le_trans hq2_r (by exact_mod_cast le_of_lt hq23)
    have hq4_r : (0 : ℝ) ≤ (q₄ : ℝ) := le_trans hq3_r (by exact_mod_cast hq34)
    have hab : a ≤ b := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r, Real.coe_toNNReal _ hq2_r]
      exact_mod_cast hq12
    have hbc : b < c := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq2_r, Real.coe_toNNReal _ hq3_r]
      exact_mod_cast hq23
    have hcd : c ≤ d := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq3_r, Real.coe_toNNReal _ hq4_r]
      exact_mod_cast hq34
    let X : Ω → ℝ := fun ω => sSup ((fun t => W t ω - W b ω) '' Icc a b)
    let Z : Ω → ℝ := fun ω => sSup ((fun t => W t ω - W c ω) '' Icc c d)
    let Y : Ω → ℝ := fun ω => W c ω - W b ω
    have hX_shift : ∀ ω, sSup ((fun t => W t ω) '' Icc a b) = X ω + W b ω := by
      intro ω
      have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
      obtain ⟨tm, htm_mem, htm⟩ := isCompact_Icc.exists_isMaxOn hne (hW.2.2.1 ω).continuousOn
      have h1 : sSup ((fun t => W t ω) '' Icc a b) = W tm ω :=
        le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact htm ht))
          (le_csSup (isCompact_Icc.image (hW.2.2.1 ω)).bddAbove ⟨tm, htm_mem, rfl⟩)
      have h2 : X ω = W tm ω - W b ω :=
        le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact sub_le_sub_right (htm ht) _))
          (le_csSup (isCompact_Icc.image ((hW.2.2.1 ω).sub continuous_const)).bddAbove ⟨tm, htm_mem, rfl⟩)
      rw [h1, h2]; ring
    have hZ_shift : ∀ ω, sSup ((fun t => W t ω) '' Icc c d) = Z ω + W c ω := by
      intro ω
      have hne : (Icc c d).Nonempty := ⟨c, le_rfl, hcd⟩
      obtain ⟨tm, htm_mem, htm⟩ := isCompact_Icc.exists_isMaxOn hne (hW.2.2.1 ω).continuousOn
      have h1 : sSup ((fun t => W t ω) '' Icc c d) = W tm ω :=
        le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact htm ht))
          (le_csSup (isCompact_Icc.image (hW.2.2.1 ω)).bddAbove ⟨tm, htm_mem, rfl⟩)
      have h2 : Z ω = W tm ω - W c ω :=
        le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact sub_le_sub_right (htm ht) _))
          (le_csSup (isCompact_Icc.image ((hW.2.2.1 ω).sub continuous_const)).bddAbove ⟨tm, htm_mem, rfl⟩)
      rw [h1, h2]; ring
    have hX_meas : @Measurable Ω ℝ (filt W b ⊔ future W c) _ X := by
      have hX_eq : X = fun ω =>
          ⨆ (q : {q : ℚ // a ≤ Real.toNNReal q ∧ Real.toNNReal q ≤ b} ⊕ Fin 2),
            match q with
            | Sum.inl r => W (Real.toNNReal r.1) ω - W b ω
            | Sum.inr 0 => W a ω - W b ω
            | Sum.inr 1 => W b ω - W b ω := by
        ext ω
        exact sSup_Icc_eq_iSup_rat (fun t => W t ω - W b ω) ((hW.2.2.1 ω).sub continuous_const) hab
      rw [hX_eq]
      refine Measurable.iSup fun q => ?_
      cases q with
      | inl r =>
        exact ((measurable_filt_eval W r.2.2).mono le_sup_left le_rfl).sub
          ((measurable_filt_eval W le_rfl).mono le_sup_left le_rfl)
      | inr i =>
        fin_cases i
        · exact ((measurable_filt_eval W hab).mono le_sup_left le_rfl).sub
            ((measurable_filt_eval W le_rfl).mono le_sup_left le_rfl)
        · exact ((measurable_filt_eval W le_rfl).mono le_sup_left le_rfl).sub
            ((measurable_filt_eval W le_rfl).mono le_sup_left le_rfl)
    have hZ_meas : @Measurable Ω ℝ (filt W b ⊔ future W c) _ Z := by
      have hZ_eq : Z = fun ω =>
          ⨆ (q : {q : ℚ // c ≤ Real.toNNReal q ∧ Real.toNNReal q ≤ d} ⊕ Fin 2),
            match q with
            | Sum.inl r => W (Real.toNNReal r.1) ω - W c ω
            | Sum.inr 0 => W c ω - W c ω
            | Sum.inr 1 => W d ω - W c ω := by
        ext ω
        exact sSup_Icc_eq_iSup_rat (fun t => W t ω - W c ω) ((hW.2.2.1 ω).sub continuous_const) hcd
      rw [hZ_eq]
      refine Measurable.iSup fun q => ?_
      cases q with
      | inl r => exact (measurable_future_inc W r.2.1).mono le_sup_right le_rfl
      | inr i =>
        fin_cases i
        · exact (measurable_future_inc W le_rfl).mono le_sup_right le_rfl
        · exact (measurable_future_inc W hcd).mono le_sup_right le_rfl
    have hind : Y ⟂ᵢ[P] (fun ω => X ω - Z ω) := by
      have hind_ms := indep_mid_outer hW h0 (le_of_lt hbc)
      exact indep_of_indep_of_le_right hind_ms (hX_meas.sub hZ_meas).comap_le
    have hY_meas : Measurable Y := (hW.1 c).sub (hW.1 b)
    have hXZ_meas : Measurable (fun ω => X ω - Z ω) :=
      (hX_meas.sub hZ_meas).mono (sup_le (filt_le hW b) (future_le hW c)) le_rfl
    have heq_set : {ω | ¬ ((0 : ℚ) ≤ q₁ → q₁ ≤ q₂ → q₂ < q₃ → q₃ ≤ q₄ →
        sSup ((fun t => W t ω) '' Icc a b) ≠ sSup ((fun t => W t ω) '' Icc c d))} =
        (fun ω => (Y ω, X ω - Z ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage]
      constructor
      · intro h
        have he : sSup ((fun t => W t ω) '' Icc a b) = sSup ((fun t => W t ω) '' Icc c d) := by
          by_contra hne; exact h (fun _ _ _ _ => hne)
        rw [hX_shift ω, hZ_shift ω] at he
        dsimp [Y]; linarith
      · intro h h1
        have he : sSup ((fun t => W t ω) '' Icc a b) = sSup ((fun t => W t ω) '' Icc c d) := by
          rw [hX_shift ω, hZ_shift ω]; dsimp [Y] at h; linarith
        exact h1 hq1 hq12 hq23 hq34 he
    have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [heq_set, ← Measure.map_apply (hY_meas.prodMk hXZ_meas) hdiag_meas,
      (indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable hXZ_meas.aemeasurable).mp hind,
      Measure.prod_apply_symm hdiag_meas]
    have hY_law : P.map Y = gaussianReal 0 (c - b) := hW.2.2.2.1 b c (le_of_lt hbc)
    have hcb_ne : c - b ≠ 0 := ne_of_gt (tsub_pos_of_lt hbc)
    have hnull : ∀ x : ℝ, (P.map Y) ((fun y => (y, x)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro x
      have : ((fun y => (y, x)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {x} := by ext y; simp
      rw [this, hY_law]
      exact gaussianReal_singleton_zero 0 hcb_ne x
    simp only [hnull, lintegral_zero]
  · have hempty : {ω | ¬ ((0 : ℚ) ≤ q₁ → q₁ ≤ q₂ → q₂ < q₃ → q₃ ≤ q₄ →
        sSup ((fun t => W t ω) '' Icc (Real.toNNReal q₁) (Real.toNNReal q₂)) ≠
        sSup ((fun t => W t ω) '' Icc (Real.toNNReal q₃) (Real.toNNReal q₄)))} = ∅ := by
      ext ω; simp; tauto
    rw [hempty, measure_empty]

/-! ### Section 5: Lévy maximal inequality and piecewise-linear tube positivity -/

lemma levy_max_ineq_fin {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hsym_pos : ∀ k : Fin n,
      1 / 2 ≤ P {ω | 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 < i.1), X i ω})
    (hsym_neg : ∀ k : Fin n,
      1 / 2 ≤ P {ω | ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 < i.1), X i ω ≤ 0})
    (R : ℝ) :
    P {ω | ∃ k : Fin n, R ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 ≤ k.1), X i ω|} ≤
      2 * P {ω | R ≤ |∑ i : Fin n, X i ω|} := by
  let S : Fin n → Ω → ℝ := fun k ω =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 ≤ k.1), X i ω
  let T : Fin n → Ω → ℝ := fun k ω =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 < i.1), X i ω
  have hST : ∀ k ω, S k ω + T k ω = ∑ i : Fin n, X i ω := by
    intro k ω
    dsimp [S, T]
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n => i.1 ≤ k.1) (fun i => X i ω)
    have hnot : (Finset.univ.filter fun i : Fin n => ¬ i.1 ≤ k.1) =
        Finset.univ.filter fun i : Fin n => k.1 < i.1 := by
      ext i; simp [not_le]
    rw [hnot] at h1
    exact h1
  let F : Fin n → Set Ω := fun k => {ω | R ≤ |S k ω| ∧ ∀ j : Fin n, j < k → |S j ω| < R}
  let Fp : Fin n → Set Ω := fun k => F k ∩ {ω | 0 ≤ S k ω}
  let Fn : Fin n → Set Ω := fun k => F k ∩ {ω | S k ω < 0}
  let G : Fin n → Set Ω := fun k => (Fp k ∩ {ω | 0 ≤ T k ω}) ∪ (Fn k ∩ {ω | T k ω ≤ 0})
  have hF_disj : Pairwise (Function.onFun Disjoint F) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro ω hj hk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact not_lt_of_ge hj.1 (hk.2 j hlt)
    · exact not_lt_of_ge hk.1 (hj.2 k hgt)
  have hG_sub_F : ∀ k, G k ⊆ F k := by
    intro k ω hω
    rcases hω with ⟨⟨hF, _⟩, _⟩ | ⟨⟨hF, _⟩, _⟩ <;> exact hF
  have hG_disj : Pairwise (Function.onFun Disjoint G) := fun j k hjk =>
    (hF_disj hjk).mono (hG_sub_F j) (hG_sub_F k)
  have hG_sub_tot : (⋃ k : Fin n, G k) ⊆ {ω | R ≤ |∑ i : Fin n, X i ω|} := by
    intro ω hω
    obtain ⟨k, hk⟩ := mem_iUnion.mp hω
    rw [mem_ofPred_eq, ← hST k ω]
    rcases hk with ⟨⟨⟨hRk, _⟩, hpos⟩, hTpos⟩ | ⟨⟨⟨hRk, _⟩, hneg⟩, hTneg⟩
    · have hpos' : 0 ≤ S k ω := hpos
      have hTpos' : 0 ≤ T k ω := hTpos
      rw [abs_of_nonneg hpos'] at hRk
      rw [abs_of_nonneg (add_nonneg hpos' hTpos')]
      linarith
    · have hneg' : S k ω < 0 := hneg
      have hTneg' : T k ω ≤ 0 := hTneg
      rw [abs_of_neg hneg'] at hRk
      rw [abs_of_neg (add_neg_of_neg_of_nonpos hneg' hTneg')]
      linarith
  have hF_union : {ω | ∃ k : Fin n, R ≤ |S k ω|} = ⋃ k : Fin n, F k := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, F]
    constructor
    · intro h
      let m := Nat.find (show ∃ m : ℕ, ∃ hm : m < n, R ≤ |S ⟨m, hm⟩ ω| from
        let ⟨k, hk⟩ := h; ⟨k.1, k.2, hk⟩)
      have hm_spec := Nat.find_spec (show ∃ m : ℕ, ∃ hm : m < n, R ≤ |S ⟨m, hm⟩ ω| from
        let ⟨k, hk⟩ := h; ⟨k.1, k.2, hk⟩)
      obtain ⟨hm_lt, hm_ge⟩ := hm_spec
      refine ⟨⟨m, hm_lt⟩, hm_ge, fun j hj => ?_⟩
      by_contra hge
      exact Nat.find_min _ hj ⟨j.2, not_lt.mp hge⟩
    · rintro ⟨k, hk, _⟩; exact ⟨k, hk⟩
  have hS_meas : ∀ j : Fin n, Measurable (S j) := fun j =>
    Finset.measurable_sum _ fun i _ => hmeas i
  have hT_meas : ∀ k : Fin n, Measurable (T k) := fun k =>
    Finset.measurable_sum _ fun i _ => hmeas i
  have hF_meas : ∀ k : Fin n, MeasurableSet (F k) := fun k => by
    have heq : F k = {ω | R ≤ |S k ω|} ∩ ⋂ j : Fin n, ⋂ _ : j < k, {ω | |S j ω| < R} := by
      ext ω; simp [F]
    rw [heq]
    exact ((isClosed_le continuous_const continuous_abs).measurableSet.preimage (hS_meas k)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (isOpen_lt continuous_abs continuous_const).measurableSet.preimage (hS_meas j))
  have hG_meas : ∀ k : Fin n, MeasurableSet (G k) := fun k =>
    (((hF_meas k).inter (measurableSet_le measurable_const (hS_meas k))).inter
      (measurableSet_le measurable_const (hT_meas k))).union
    (((hF_meas k).inter (measurableSet_lt (hS_meas k) measurable_const)).inter
      (measurableSet_le (hT_meas k) measurable_const))
  have hG_lb : ∀ k : Fin n, (1 / 2 : ℝ≥0∞) * P (F k) ≤ P (G k) := by
    intro k
    let I_le : Finset (Fin n) := Finset.univ.filter fun i => i.1 ≤ k.1
    let I_gt : Finset (Fin n) := Finset.univ.filter fun i => k.1 < i.1
    have hdisj_I : Disjoint I_le I_gt := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I_le, I_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hind := hX.indepFun_finset I_le I_gt hdisj_I hmeas
    have hS_le : ∀ j : Fin n, j ≤ k →
        @Measurable Ω ℝ (MeasurableSpace.comap (fun ω (i : I_le) => X i.1 ω) inferInstance) _ (S j) := by
      intro j hjk
      let f : (I_le → ℝ) → ℝ := fun v => ∑ i : I_le, if i.1.1 ≤ j.1 then v i else 0
      have hf : Measurable f := Finset.measurable_sum _ fun i _ => by
        by_cases hi : i.1.1 ≤ j.1
        · simp [hi]; exact measurable_pi_apply i
        · simp [hi]
      have heq : S j = f ∘ (fun ω (i : I_le) => X i.1 ω) := by
        ext ω; simp only [S, f, Function.comp_apply]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i hi => ⟨i, by
          simp only [I_le, Finset.mem_filter, Finset.mem_univ, true_and]
          exact le_trans (Finset.mem_filter.mp hi).2 hjk⟩) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
        · intro _ _; rfl
      rw [heq]; exact hf.comp (comap_measurable _)
    have hT_gt : @Measurable Ω ℝ (MeasurableSpace.comap (fun ω (i : I_gt) => X i.1 ω) inferInstance) _ (T k) := by
      let g : (I_gt → ℝ) → ℝ := fun v => ∑ i : I_gt, v i
      have hg : Measurable g := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
      have heq : T k = g ∘ (fun ω (i : I_gt) => X i.1 ω) := by
        ext ω; simp only [T, g, Function.comp_apply, I_gt]
        exact (Finset.sum_attach _ _).symm
      rw [heq]; exact hg.comp (comap_measurable _)
    have hFk_le : MeasurableSet[MeasurableSpace.comap (fun ω (i : I_le) => X i.1 ω) inferInstance] (F k) := by
      have heq : F k = {ω | R ≤ |S k ω|} ∩ ⋂ j : Fin n, ⋂ _ : j < k, {ω | |S j ω| < R} := by
        ext ω; simp [F]
      rw [heq]
      refine ((isClosed_le continuous_const continuous_abs).measurableSet.preimage (hS_le k le_rfl)).inter ?_
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hjk => ?_
      exact (isOpen_lt continuous_abs continuous_const).measurableSet.preimage (hS_le j (le_of_lt hjk))
    have hFp_le : MeasurableSet[MeasurableSpace.comap (fun ω (i : I_le) => X i.1 ω) inferInstance] (Fp k) :=
      hFk_le.inter (measurableSet_Ici.preimage (hS_le k le_rfl))
    have hFn_le : MeasurableSet[MeasurableSpace.comap (fun ω (i : I_le) => X i.1 ω) inferInstance] (Fn k) :=
      hFk_le.inter (measurableSet_Iio.preimage (hS_le k le_rfl))
    have hTp_gt : MeasurableSet[MeasurableSpace.comap (fun ω (i : I_gt) => X i.1 ω) inferInstance] {ω | 0 ≤ T k ω} :=
      measurableSet_Ici.preimage hT_gt
    have hTn_gt : MeasurableSet[MeasurableSpace.comap (fun ω (i : I_gt) => X i.1 ω) inferInstance] {ω | T k ω ≤ 0} :=
      measurableSet_Iic.preimage hT_gt
    have hdisj_pn : Disjoint (Fp k ∩ {ω | 0 ≤ T k ω}) (Fn k ∩ {ω | T k ω ≤ 0}) := by
      rw [Set.disjoint_left]; rintro ω ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
      exact not_lt_of_ge (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2)
    have hdisj_pn0 : Disjoint (Fp k) (Fn k) := by
      rw [Set.disjoint_left]; rintro ω ⟨_, h1⟩ ⟨_, h2⟩
      exact not_lt_of_ge (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2)
    have hunion_F : F k = Fp k ∪ Fn k := by
      ext ω; simp only [Fp, Fn, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro h; rcases le_or_gt 0 (S k ω) with hp | hn; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hn⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hFn_m : MeasurableSet (Fn k) := (hF_meas k).inter (measurableSet_lt (hS_meas k) measurable_const)
    have hGn_m : MeasurableSet (Fn k ∩ {ω | T k ω ≤ 0}) :=
      hFn_m.inter (measurableSet_le (hT_meas k) measurable_const)
    rw [show P (G k) = P (Fp k ∩ {ω | 0 ≤ T k ω}) + P (Fn k ∩ {ω | T k ω ≤ 0}) from
      measure_union hdisj_pn hGn_m,
      (Indep_iff _ _ _).mp hind (Fp k) _ hFp_le hTp_gt,
      (Indep_iff _ _ _).mp hind (Fn k) _ hFn_le hTn_gt,
      hunion_F, measure_union hdisj_pn0 hFn_m, mul_add]
    exact add_le_add
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hsym_pos k) zero_le)
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hsym_neg k) zero_le)
  have hsum : (1 / 2 : ℝ≥0∞) * P (⋃ k : Fin n, F k) ≤ P (⋃ k : Fin n, G k) := by
    rw [measure_iUnion hF_disj hF_meas, measure_iUnion hG_disj hG_meas,
      tsum_fintype, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hG_lb k
  have h2le : P {ω | ∃ k : Fin n, R ≤ |S k ω|} ≤ 2 * P {ω | R ≤ |∑ i : Fin n, X i ω|} := by
    rw [hF_union]
    have h1 : (1 / 2 : ℝ≥0∞) * P (⋃ k : Fin n, F k) ≤ P {ω | R ≤ |∑ i : Fin n, X i ω|} :=
      le_trans hsum (measure_mono hG_sub_tot)
    calc P (⋃ k : Fin n, F k)
        = 2 * ((1 / 2 : ℝ≥0∞) * P (⋃ k : Fin n, F k)) := by
            rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 2 * P {ω | R ≤ |∑ i : Fin n, X i ω|} := mul_le_mul_of_nonneg_left h1 zero_le
  exact h2le

/-- Lévy's maximal inequality for Brownian motion on `[0, h]`. -/
lemma brownian_sup_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (h0 : ∀ ω, W 0 ω = 0) {h : ℝ≥0} (hh : 0 < h)
    {R : ℝ} (hR : 0 < R) :
    P {ω | ∃ s ∈ Icc 0 h, R < |W s ω|} ≤ 2 * ENNReal.ofReal ((h : ℝ) / R ^ 2) := by
  let D : ℕ → Set Ω := fun m =>
    {ω | ∃ k : Fin (2 ^ m), R < |W (((k.1 + 1 : ℕ) : ℝ≥0) * (h / (2 ^ m : ℝ≥0))) ω|}
  have hD_mono : Monotone D := by
    intro m₁ m₂ hm
    have hstep : ∀ m, D m ⊆ D (m + 1) := by
      intro m ω ⟨k, hk⟩
      refine ⟨⟨2 * k.1 + 1, by
        have hk2 := k.2
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega⟩, ?_⟩
      convert hk using 3
      ext
      simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_pow,
        NNReal.coe_ofNat, pow_succ]
      push_cast; ring
    exact monotone_nat_of_le_succ hstep hm
  have hcover : {ω | ∃ s ∈ Icc 0 h, R < |W s ω|} ⊆ ⋃ m : ℕ, D m := by
    intro ω ⟨s, hs, hRs⟩
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hW.2.2.1 ω).continuousAt (|W s ω| - R) (by linarith)
    obtain ⟨m, hm⟩ := exists_nat_gt ((h : ℝ) / δ)
    have hpow_gt : (h : ℝ) / δ < (2 : ℝ) ^ m := lt_trans hm (by exact_mod_cast Nat.lt_two_pow_self)
    have hstep_lt : (h : ℝ) / (2 : ℝ) ^ m < δ := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hδ).mp hpow_gt
      linarith
    -- Pick k in Fin (2^m) such that (k+1)/2^m * h is within step of s
    let r : ℝ := (s : ℝ) / ((h : ℝ) / (2 : ℝ) ^ m)
    have hr_nn : 0 ≤ r := by positivity
    let idx : ℕ := min (⌊r⌋₊) (2 ^ m - 1)
    have hidx_lt : idx < 2 ^ m := by
      have hpos : 0 < 2 ^ m := by positivity
      exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hpos zero_lt_one)
    let t : ℝ≥0 := ((idx + 1 : ℕ) : ℝ≥0) * (h / (2 ^ m : ℝ≥0))
    have hdist : dist t s < δ := by
      rw [NNReal.dist_eq, abs_lt]
      have hstep_pos : 0 < (h : ℝ) / (2 : ℝ) ^ m := by positivity
      have ht_coe : (t : ℝ) = ((idx : ℝ) + 1) * ((h : ℝ) / (2 : ℝ) ^ m) := by
        simp [t, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow]
      have hs_eq : (s : ℝ) = r * ((h : ℝ) / (2 : ℝ) ^ m) := by
        dsimp [r]; field_simp [ne_of_gt hstep_pos]
      have hr_le : r ≤ (2 : ℝ) ^ m := by
        dsimp [r]
        rw [div_le_iff₀ hstep_pos]
        have h1 : (s : ℝ) ≤ (h : ℝ) := hs.2
        have h2 : (2 : ℝ) ^ m * ((h : ℝ) / (2 : ℝ) ^ m) = (h : ℝ) := by
          field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
        linarith
      have hdiff : |(t : ℝ) - (s : ℝ)| ≤ (h : ℝ) / (2 : ℝ) ^ m := by
        rw [ht_coe, hs_eq, ← sub_mul, abs_mul, abs_of_pos hstep_pos]
        have habs : |((idx : ℝ) + 1) - r| ≤ 1 := by
          rw [abs_le]
          by_cases hfl : ⌊r⌋₊ ≤ 2 ^ m - 1
          · have hidx_eq : idx = ⌊r⌋₊ := min_eq_left hfl
            rw [hidx_eq]
            have h1 := Nat.floor_le hr_nn
            have h2 := Nat.lt_floor_add_one r
            constructor <;> linarith
          · have hidx_eq : idx = 2 ^ m - 1 := min_eq_right (le_of_not_ge hfl)
            have hfl_ge : 2 ^ m ≤ ⌊r⌋₊ := by omega
            have hr_ge : (2 : ℝ) ^ m ≤ r := by
              have := Nat.floor_le hr_nn
              have hcast : ((2 ^ m : ℕ) : ℝ) ≤ (⌊r⌋₊ : ℝ) := Nat.cast_le.mpr hfl_ge
              simpa using le_trans hcast this
            have hreq : r = (2 : ℝ) ^ m := le_antisymm hr_le hr_ge
            have h1 : (idx : ℝ) + 1 = (2 : ℝ) ^ m := by
              rw [hidx_eq]
              have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
              have : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = ((2 ^ m : ℕ) : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hpos
              simpa using this
            rw [h1, hreq]; norm_num
        nlinarith
      have := lt_of_le_of_lt hdiff hstep_lt
      exact abs_lt.mp this
    have hWd : |W t ω - W s ω| < |W s ω| - R := by
      simpa [Real.dist_eq] using hcont hdist
    have hRlt : R < |W t ω| := by
      have htri : |W s ω| - |W t ω| ≤ |W t ω - W s ω| := by
        have := abs_sub_abs_le_abs_sub (W s ω) (W t ω)
        rwa [abs_sub_comm] at this
      linarith
    exact mem_iUnion.mpr ⟨m, ⟨idx, hidx_lt⟩, hRlt⟩
  have hD_le : ∀ m : ℕ, P (D m) ≤ 2 * ENNReal.ofReal ((h : ℝ) / R ^ 2) := by
    intro m
    let n := 2 ^ m
    have hn_pos : 0 < n := by positivity
    let step : ℝ≥0 := h / (n : ℝ≥0)
    have hstep_pos : 0 < step := div_pos hh (by positivity)
    let u : Fin (n + 1) → ℝ≥0 := fun i => (i.1 : ℝ≥0) * step
    have hu_mono : Monotone u := fun _ _ hij =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le
    let X : Fin n → Ω → ℝ := fun i ω => W (u i.succ) ω - W (u i.castSucc) ω
    have hX_ind : iIndepFun X P := hW.2.2.2.2 n u hu_mono
    have hX_meas : ∀ i, Measurable (X i) := fun i => (hW.1 _).sub (hW.1 _)
    have hsum_k : ∀ (k : Fin n) (ω : Ω),
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 ≤ k.1), X i ω = W (u k.succ) ω := by
      intro k ω
      have ht := bm_telescope W u 0 k.succ (Fin.zero_le _) ω
      have hu0 : u 0 = 0 := by simp [u]
      rw [hu0, h0 ω, sub_zero] at ht
      rw [ht]
      congr 1; ext i; simp [Fin.val_succ, Nat.lt_succ_iff]
    have hsum_tot : ∀ ω, ∑ i : Fin n, X i ω = W h ω := by
      intro ω
      have ht := bm_telescope W u 0 ⟨n, Nat.lt_succ_self n⟩ (Fin.zero_le _) ω
      have hu0 : u 0 = 0 := by simp [u]
      have hun : u ⟨n, Nat.lt_succ_self n⟩ = h := by
        ext; simp only [u, step, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      rw [hu0, h0 ω, sub_zero, hun] at ht
      rw [ht]
      congr 1; ext i; simp [i.2]
    have htail_eq : ∀ (k : Fin n) (ω : Ω),
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 < i.1), X i ω =
          W h ω - W (u k.succ) ω := by
      intro k ω
      have ht := bm_telescope W u k.succ ⟨n, Nat.lt_succ_self n⟩ (by simp [Fin.le_iff_val_le_val]) ω
      have hun : u ⟨n, Nat.lt_succ_self n⟩ = h := by
        ext; simp only [u, step, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      rw [hun] at ht
      rw [ht]
      congr 1; ext i; simp [Fin.val_succ, Nat.succ_le_iff, i.2]
    have hsym_pos : ∀ k : Fin n,
        1 / 2 ≤ P {ω | 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 < i.1), X i ω} := by
      intro k
      simp_rw [htail_eq k]
      have hle : u k.succ ≤ h := by
        have hun : u ⟨n, Nat.lt_succ_self n⟩ = h := by
          ext; simp only [u, step, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn0]
        rw [← hun]; exact hu_mono (by simp [Fin.le_iff_val_le_val])
      by_cases heq : h - u k.succ = 0
      · have hukh : u k.succ = h := le_antisymm hle (tsub_eq_zero_iff_le.mp heq)
        simp only [hukh, sub_self, le_refl, ofPred_true, measure_univ]
        have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [h12, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · have hmap := hW.2.2.2.1 (u k.succ) h hle
        have hm : Measurable (fun ω => W h ω - W (u k.succ) ω) := (hW.1 h).sub (hW.1 _)
        have h1 : P {ω | 0 ≤ W h ω - W (u k.succ) ω} = gaussianReal 0 (h - u k.succ) (Ici 0) := by
          rw [← hmap, Measure.map_apply hm measurableSet_Ici]; rfl
        rw [h1, gaussianReal_Ici_zero_eq_half heq]
    have hsym_neg : ∀ k : Fin n,
        1 / 2 ≤ P {ω | ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 < i.1), X i ω ≤ 0} := by
      intro k
      simp_rw [htail_eq k]
      have hle : u k.succ ≤ h := by
        have hun : u ⟨n, Nat.lt_succ_self n⟩ = h := by
          ext; simp only [u, step, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn0]
        rw [← hun]; exact hu_mono (by simp [Fin.le_iff_val_le_val])
      by_cases heq : h - u k.succ = 0
      · have hukh : u k.succ = h := le_antisymm hle (tsub_eq_zero_iff_le.mp heq)
        simp only [hukh, sub_self, le_refl, ofPred_true, measure_univ]
        have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [h12, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · have hmap := hW.2.2.2.1 (u k.succ) h hle
        have hm : Measurable (fun ω => W h ω - W (u k.succ) ω) := (hW.1 h).sub (hW.1 _)
        have h1 : P {ω | W h ω - W (u k.succ) ω ≤ 0} = gaussianReal 0 (h - u k.succ) (Iic 0) := by
          rw [← hmap, Measure.map_apply hm measurableSet_Iic]; rfl
        rw [h1, gaussianReal_Iic_zero_eq_half heq]
    have hlevy := levy_max_ineq_fin hX_ind hX_meas hsym_pos hsym_neg R
    have hD_sub : D m ⊆ {ω | ∃ k : Fin n,
        R ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 ≤ k.1), X i ω|} := by
      intro ω ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hsum_k k ω]
      have huk : u k.succ = ((k.1 + 1 : ℕ) : ℝ≥0) * (h / (2 ^ m : ℝ≥0)) := by
        simp [u, step, n]
      rw [huk]
      exact le_of_lt hk
    have htot_eq : P {ω | R ≤ |∑ i : Fin n, X i ω|} = gaussianReal 0 h {x : ℝ | R ≤ |x|} := by
      simp_rw [hsum_tot]
      have hmap := hW.2.2.2.1 0 h zero_le
      simp only [h0, sub_zero, tsub_zero] at hmap
      rw [← hmap, Measure.map_apply (hW.1 h) (isClosed_le continuous_const continuous_abs).measurableSet]
      rfl
    calc P (D m)
        ≤ P {ω | ∃ k : Fin n, R ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 ≤ k.1), X i ω|} :=
          measure_mono hD_sub
      _ ≤ 2 * P {ω | R ≤ |∑ i : Fin n, X i ω|} := hlevy
      _ = 2 * gaussianReal 0 h {x : ℝ | R ≤ |x|} := by rw [htot_eq]
      _ ≤ 2 * ENNReal.ofReal ((h : ℝ) / R ^ 2) :=
          mul_le_mul_of_nonneg_left (gaussianReal_tail_chebyshev hR) zero_le
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hD_mono
  have hle_u : P (⋃ m : ℕ, D m) ≤ 2 * ENNReal.ofReal ((h : ℝ) / R ^ 2) :=
    le_of_tendsto hlim (Eventually.of_forall hD_le)
  exact le_trans (measure_mono hcover) hle_u

/-- A single-step increment tube event has positive probability for small enough `h`
(with threshold `h₀` universal across all Brownian motions). -/
lemma brownian_single_step_pos (m : ℝ) {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    ∃ h₀ : ℝ≥0, 0 < h₀ ∧
      ∀ h : ℝ≥0, 0 < h → h ≤ h₀ →
        ∃ p : ℝ≥0∞, 0 < p ∧
          ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {W : ℝ≥0 → Ω → ℝ}, IsBM P W → (∀ ω, W 0 ω = 0) →
            p ≤ P {ω | |W h ω - m * (h : ℝ)| < η * (h : ℝ) ∧ ∀ s ∈ Icc 0 h, |W s ω| ≤ R} := by
  obtain ⟨c, hc, hlb⟩ := gaussianReal_small_interval_lb m hη
  let h₁ : ℝ := min 1 ((c * R ^ 2 / 4) ^ 2)
  have hh1 : 0 < h₁ := lt_min zero_lt_one (by positivity)
  refine ⟨⟨h₁, le_of_lt hh1⟩, hh1, fun h hh hhle => ?_⟩
  have hh_le1 : h ≤ 1 := by
    rw [← NNReal.coe_le_coe]; exact le_trans (NNReal.coe_le_coe.mpr hhle) (min_le_left _ _)
  have hh_pos : (0 : ℝ) < (h : ℝ) := hh
  have hh_sqrt_lt : 2 * ((h : ℝ) / R ^ 2) < c * Real.sqrt (h : ℝ) := by
    have hsqrt_le : Real.sqrt (h : ℝ) ≤ c * R ^ 2 / 4 := by
      have hsq : (h : ℝ) ≤ (c * R ^ 2 / 4) ^ 2 := le_trans (NNReal.coe_le_coe.mpr hhle) (min_le_right _ _)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ c * R ^ 2 / 4)]
      exact Real.sqrt_le_sqrt hsq
    have hsr : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    rw [mul_div_assoc', div_lt_iff₀ hR2]
    nlinarith [Real.mul_self_sqrt (le_of_lt hh_pos)]
  refine ⟨ENNReal.ofReal (c * Real.sqrt (h : ℝ) - 2 * ((h : ℝ) / R ^ 2)),
    ENNReal.ofReal_pos.mpr (sub_pos.mpr hh_sqrt_lt), fun {Ω} _ {P} _ {W} hW h0 => ?_⟩
  let A : Set Ω := {ω | |W h ω - m * (h : ℝ)| < η * (h : ℝ)}
  let B : Set Ω := {ω | ∃ s ∈ Icc 0 h, R < |W s ω|}
  have hA_eq : A = (W h) ⁻¹' Ioo (m * (h : ℝ) - η * (h : ℝ)) (m * (h : ℝ) + η * (h : ℝ)) := by
    ext ω; simp only [A, mem_ofPred_eq, mem_preimage, mem_Ioo, abs_lt]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hA_lb : ENNReal.ofReal (c * Real.sqrt (h : ℝ)) ≤ P A := by
    rw [hA_eq]
    have hmap := hW.2.2.2.1 0 h zero_le
    simp only [h0, sub_zero, tsub_zero] at hmap
    rw [← Measure.map_apply (hW.1 h) measurableSet_Ioo, hmap]
    exact hlb h hh hh_le1
  have hB_ub : P B ≤ ENNReal.ofReal (2 * ((h : ℝ) / R ^ 2)) := by
    have h1 := brownian_sup_tail hW h0 hh hR
    rwa [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at h1
  have hAB_sub : A ⊆ (A ∩ Bᶜ) ∪ B := fun ω hω => by
    by_cases hB : ω ∈ B; exact Or.inr hB; exact Or.inl ⟨hω, hB⟩
  have hcompl_sub : A ∩ Bᶜ ⊆ {ω | |W h ω - m * (h : ℝ)| < η * (h : ℝ) ∧ ∀ s ∈ Icc 0 h, |W s ω| ≤ R} := by
    rintro ω ⟨hA, hB⟩
    refine ⟨hA, fun s hs => ?_⟩
    by_contra hlt
    exact hB ⟨s, hs, not_le.mp hlt⟩
  have hle_diff : ENNReal.ofReal (c * Real.sqrt (h : ℝ) - 2 * ((h : ℝ) / R ^ 2)) ≤ P (A ∩ Bᶜ) := by
    rw [ENNReal.ofReal_sub _ (by positivity)]
    refine tsub_le_iff_right.mpr ?_
    calc ENNReal.ofReal (c * Real.sqrt (h : ℝ)) ≤ P A := hA_lb
      _ ≤ P ((A ∩ Bᶜ) ∪ B) := measure_mono hAB_sub
      _ ≤ P (A ∩ Bᶜ) + P B := measure_union_le _ _
      _ ≤ P (A ∩ Bᶜ) + ENNReal.ofReal (2 * ((h : ℝ) / R ^ 2)) := add_le_add le_rfl hB_ub
  exact le_trans hle_diff (measure_mono hcompl_sub)

lemma measurableSet_Icc_abs_le_future {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (a b : ℝ≥0) (hab : a ≤ b) (R : ℝ) :
    MeasurableSet[future W a] {ω | ∀ s ∈ Icc a b, |W s ω - W a ω| ≤ R} := by
  have heq : {ω | ∀ s ∈ Icc a b, |W s ω - W a ω| ≤ R} =
      ({ω | |W a ω - W a ω| ≤ R} ∩ {ω | |W b ω - W a ω| ≤ R}) ∩
      ⋂ q : {q : ℚ // a ≤ Real.toNNReal q ∧ Real.toNNReal q ≤ b},
        {ω | |W (Real.toNNReal q.1) ω - W a ω| ≤ R} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      exact ⟨⟨h a ⟨le_rfl, hab⟩, h b ⟨hab, le_rfl⟩⟩, fun q => h (Real.toNNReal q.1) q.2⟩
    · rintro ⟨⟨ha, hb⟩, hq⟩ s hs
      by_cases hsa : s = a
      · subst hsa; exact ha
      · by_cases hsb : s = b
        · subst hsb; exact hb
        · have hlt_a : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
          have hlt_b : s < b := lt_of_le_of_ne hs.2 hsb
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
            ((hW.2.2.1 ω).sub (continuous_const (y := W a ω))).continuousAt ε hε
          let lo : ℝ := max (a : ℝ) ((s : ℝ) - δ / 2)
          let hi : ℝ := min (b : ℝ) ((s : ℝ) + δ / 2)
          have hlohi : lo < hi := by
            simp only [lo, hi, max_lt_iff, lt_min_iff]
            exact ⟨⟨NNReal.coe_lt_coe.mpr (lt_trans hlt_a hlt_b), by linarith⟩,
                   ⟨by linarith [NNReal.coe_lt_coe.mpr hlt_b], by linarith⟩⟩
          obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlohi
          have hq_r : (0 : ℝ) ≤ (q : ℝ) := le_trans a.2 (le_trans (le_max_left _ _) (le_of_lt hqlo))
          have hqa : a ≤ Real.toNNReal q := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
            exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hqlo)
          have hqb : Real.toNNReal q ≤ b := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
            exact le_of_lt (lt_of_lt_of_le hqhi (min_le_left _ _))
          have hdist : dist (Real.toNNReal q) s < δ := by
            rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_r, abs_lt]
            have h1 : (s : ℝ) - δ / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqlo
            have h2 : (q : ℝ) < (s : ℝ) + δ / 2 := lt_of_lt_of_le hqhi (min_le_right _ _)
            constructor <;> linarith
          have hgd : |(W (Real.toNNReal q) ω - W a ω) - (W s ω - W a ω)| < ε := by
            simpa [Real.dist_eq] using hcont hdist
          have htri : |W s ω - W a ω| - |W (Real.toNNReal q) ω - W a ω| ≤
              |(W (Real.toNNReal q) ω - W a ω) - (W s ω - W a ω)| := by
            calc |W s ω - W a ω| - |W (Real.toNNReal q) ω - W a ω|
                ≤ |(W s ω - W a ω) - (W (Real.toNNReal q) ω - W a ω)| := abs_sub_abs_le_abs_sub _ _
              _ = |(W (Real.toNNReal q) ω - W a ω) - (W s ω - W a ω)| := abs_sub_comm _ _
          linarith [hq ⟨q, hqa, hqb⟩]
  rw [heq]
  refine (((isClosed_le continuous_abs continuous_const).measurableSet.preimage
      (measurable_future_inc W le_rfl)).inter
    ((isClosed_le continuous_abs continuous_const).measurableSet.preimage
      (measurable_future_inc W hab))).inter ?_
  refine MeasurableSet.iInter fun q => ?_
  exact (isClosed_le continuous_abs continuous_const).measurableSet.preimage
    (measurable_future_inc W q.2.1)

lemma measurableSet_Icc_abs_le_filt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (a b : ℝ≥0) (hab : a ≤ b) (R : ℝ) :
    MeasurableSet[filt W b] {ω | ∀ s ∈ Icc a b, |W s ω - W a ω| ≤ R} := by
  have heq : {ω | ∀ s ∈ Icc a b, |W s ω - W a ω| ≤ R} =
      ({ω | |W a ω - W a ω| ≤ R} ∩ {ω | |W b ω - W a ω| ≤ R}) ∩
      ⋂ q : {q : ℚ // a ≤ Real.toNNReal q ∧ Real.toNNReal q ≤ b},
        {ω | |W (Real.toNNReal q.1) ω - W a ω| ≤ R} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      exact ⟨⟨h a ⟨le_rfl, hab⟩, h b ⟨hab, le_rfl⟩⟩, fun q => h (Real.toNNReal q.1) q.2⟩
    · rintro ⟨⟨ha, hb⟩, hq⟩ s hs
      by_cases hsa : s = a
      · subst hsa; exact ha
      · by_cases hsb : s = b
        · subst hsb; exact hb
        · have hlt_a : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
          have hlt_b : s < b := lt_of_le_of_ne hs.2 hsb
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
            ((hW.2.2.1 ω).sub (continuous_const (y := W a ω))).continuousAt ε hε
          let lo : ℝ := max (a : ℝ) ((s : ℝ) - δ / 2)
          let hi : ℝ := min (b : ℝ) ((s : ℝ) + δ / 2)
          have hlohi : lo < hi := by
            simp only [lo, hi, max_lt_iff, lt_min_iff]
            exact ⟨⟨NNReal.coe_lt_coe.mpr (lt_trans hlt_a hlt_b), by linarith⟩,
                   ⟨by linarith [NNReal.coe_lt_coe.mpr hlt_b], by linarith⟩⟩
          obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlohi
          have hq_r : (0 : ℝ) ≤ (q : ℝ) := le_trans a.2 (le_trans (le_max_left _ _) (le_of_lt hqlo))
          have hqa : a ≤ Real.toNNReal q := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
            exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hqlo)
          have hqb : Real.toNNReal q ≤ b := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
            exact le_of_lt (lt_of_lt_of_le hqhi (min_le_left _ _))
          have hdist : dist (Real.toNNReal q) s < δ := by
            rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_r, abs_lt]
            have h1 : (s : ℝ) - δ / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqlo
            have h2 : (q : ℝ) < (s : ℝ) + δ / 2 := lt_of_lt_of_le hqhi (min_le_right _ _)
            constructor <;> linarith
          have hgd : |(W (Real.toNNReal q) ω - W a ω) - (W s ω - W a ω)| < ε := by
            simpa [Real.dist_eq] using hcont hdist
          have htri : |W s ω - W a ω| - |W (Real.toNNReal q) ω - W a ω| ≤
              |(W (Real.toNNReal q) ω - W a ω) - (W s ω - W a ω)| := by
            calc |W s ω - W a ω| - |W (Real.toNNReal q) ω - W a ω|
                ≤ |(W s ω - W a ω) - (W (Real.toNNReal q) ω - W a ω)| := abs_sub_abs_le_abs_sub _ _
              _ = |(W (Real.toNNReal q) ω - W a ω) - (W s ω - W a ω)| := abs_sub_comm _ _
          linarith [hq ⟨q, hqa, hqb⟩]
  rw [heq]
  refine (((isClosed_le continuous_abs continuous_const).measurableSet.preimage
      ((measurable_filt_eval W hab).sub (measurable_filt_eval W hab))).inter
    ((isClosed_le continuous_abs continuous_const).measurableSet.preimage
      ((measurable_filt_eval W le_rfl).sub (measurable_filt_eval W hab)))).inter ?_
  refine MeasurableSet.iInter fun q => ?_
  exact (isClosed_le continuous_abs continuous_const).measurableSet.preimage
    ((measurable_filt_eval W q.2.2).sub (measurable_filt_eval W hab))

/-- Piecewise-linear function on `[0, 4]` with constant slope `slopes j` on `[j, j + 1]`
for `j ∈ {0, 1, 2, 3}` and `γ 0 = 0`. -/
noncomputable def pwLinear4 (slopes : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 then slopes 0 * t
  else if t ≤ 2 then slopes 0 + slopes 1 * (t - 1)
  else if t ≤ 3 then slopes 0 + slopes 1 + slopes 2 * (t - 2)
  else slopes 0 + slopes 1 + slopes 2 + slopes 3 * (t - 3)

lemma pwLinear4_zero (slopes : Fin 4 → ℝ) : pwLinear4 slopes 0 = 0 := by
  simp [pwLinear4]

lemma pwLinear4_sub_of_mem_unit (slopes : Fin 4 → ℝ) (j : Fin 4) {s t : ℝ}
    (hs1 : (j.1 : ℝ) ≤ s) (hs2 : s ≤ (j.1 : ℝ) + 1)
    (ht1 : (j.1 : ℝ) ≤ t) (ht2 : t ≤ (j.1 : ℝ) + 1) :
    pwLinear4 slopes t - pwLinear4 slopes s = slopes j * (t - s) := by
  fin_cases j
  · simp only [Fin.zero_eta, Fin.val_zero, Nat.cast_zero, zero_add] at hs1 hs2 ht1 ht2 ⊢
    unfold pwLinear4; simp only [hs2, ht2, ↓reduceIte]; ring
  · simp only [Fin.mk_one, Fin.val_one, Nat.cast_one] at hs1 hs2 ht1 ht2 ⊢
    norm_num at hs2 ht2
    unfold pwLinear4
    by_cases hs : s ≤ 1 <;> by_cases ht : t ≤ 1
    · have : s = 1 := le_antisymm hs hs1; have : t = 1 := le_antisymm ht ht1
      subst_vars; simp
    · have : s = 1 := le_antisymm hs hs1
      subst_vars; simp only [le_refl, ↓reduceIte, ht, ht2]; ring
    · have : t = 1 := le_antisymm ht ht1
      subst_vars; simp only [le_refl, ↓reduceIte, hs, hs2]; ring
    · simp only [hs, ht, hs2, ht2, ↓reduceIte]; ring
  · simp only [Fin.reduceFinMk, Fin.val_two, Nat.cast_ofNat] at hs1 hs2 ht1 ht2 ⊢
    norm_num at hs2 ht2
    unfold pwLinear4
    have hs1' : ¬ s ≤ 1 := by linarith
    have ht1' : ¬ t ≤ 1 := by linarith
    by_cases hs : s ≤ 2 <;> by_cases ht : t ≤ 2
    · have : s = 2 := le_antisymm hs hs1; have : t = 2 := le_antisymm ht ht1
      subst_vars; simp [hs1']
    · have : s = 2 := le_antisymm hs hs1
      subst_vars; simp only [hs1', ht1', le_refl, ↓reduceIte, ht, ht2]; ring
    · have : t = 2 := le_antisymm ht ht1
      subst_vars; simp only [hs1', ht1', le_refl, ↓reduceIte, hs, hs2]; ring
    · simp only [hs1', ht1', hs, ht, hs2, ht2, ↓reduceIte]; ring
  · simp only [Fin.reduceFinMk, Nat.cast_ofNat] at hs1 hs2 ht1 ht2 ⊢
    norm_num at hs2 ht2
    unfold pwLinear4
    have hs1' : ¬ s ≤ 1 := by linarith
    have ht1' : ¬ t ≤ 1 := by linarith
    have hs2' : ¬ s ≤ 2 := by linarith
    have ht2' : ¬ t ≤ 2 := by linarith
    by_cases hs : s ≤ 3 <;> by_cases ht : t ≤ 3
    · have : s = 3 := le_antisymm hs hs1; have : t = 3 := le_antisymm ht ht1
      subst_vars; simp [hs1', hs2']
    · have : s = 3 := le_antisymm hs hs1
      subst_vars; simp only [hs1', ht1', hs2', ht2', le_refl, ↓reduceIte, ht]; ring
    · have : t = 3 := le_antisymm ht ht1
      subst_vars; simp only [hs1', ht1', hs2', ht2', le_refl, ↓reduceIte, hs]; ring
    · simp only [hs1', ht1', hs2', ht2', hs, ht, ↓reduceIte]; ring

/-- Any piecewise-linear tube of radius `δ > 0` on `[0, 4]` has a universal strictly positive
lower bound on its Brownian probability (independent of the Brownian motion `(Ω, P, W)`). -/
lemma brownian_tube_pos (slopes : Fin 4 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {W : ℝ≥0 → Ω → ℝ}, IsBM P W → (∀ ω, W 0 ω = 0) →
        c₀ ≤ P {ω | ∀ t : ℝ≥0, t ≤ 4 → |W t ω - pwLinear4 slopes (t : ℝ)| < δ} := by
  let M_slope : ℝ := max 1 (max (|slopes 0|) (max (|slopes 1|) (max (|slopes 2|) (|slopes 3|))))
  have hM_pos : 0 < M_slope := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hslope_le : ∀ j : Fin 4, |slopes j| ≤ M_slope := by
    intro j; fin_cases j
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hstep_j : ∀ j : Fin 4, ∃ h₀ : ℝ≥0, 0 < h₀ ∧
      ∀ h : ℝ≥0, 0 < h → h ≤ h₀ →
        ∃ p : ℝ≥0∞, 0 < p ∧
          ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
            {W' : ℝ≥0 → Ω' → ℝ}, IsBM P' W' → (∀ ω, W' 0 ω = 0) →
            p ≤ P' {ω | |W' h ω - slopes j * (h : ℝ)| < (δ / 8) * (h : ℝ) ∧ ∀ s ∈ Icc 0 h, |W' s ω| ≤ δ / 4} :=
    fun j => brownian_single_step_pos (slopes j) (by positivity) (by positivity)
  choose h₀ hh₀_pos hh₀_spec using hstep_j
  let hmin : ℝ := min (min (h₀ 0 : ℝ) (h₀ 1 : ℝ)) (min (min (h₀ 2 : ℝ) (h₀ 3 : ℝ)) (δ / (4 * M_slope)))
  have hhmin_pos : 0 < hmin :=
    lt_min (lt_min (hh₀_pos 0) (hh₀_pos 1)) (lt_min (lt_min (hh₀_pos 2) (hh₀_pos 3)) (by positivity))
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / hmin)
  let N : ℕ := max N0 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let h : ℝ≥0 := (1 : ℝ≥0) / (N : ℝ≥0)
  have hh_pos : 0 < h := div_pos zero_lt_one (by positivity)
  have hh_lt_hmin : (h : ℝ) < hmin := by
    simp only [h, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
    have h1 : 1 / hmin < (N : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left _ _))
    rwa [div_lt_iff₀ hhmin_pos, ← div_lt_iff₀' (by positivity : (0 : ℝ) < (N : ℝ))] at h1
  have hh_le_h0 : ∀ j : Fin 4, h ≤ h₀ j := by
    intro j
    rw [← NNReal.coe_le_coe]
    refine le_of_lt (lt_of_lt_of_le hh_lt_hmin ?_)
    fin_cases j
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hMh_lt : M_slope * (h : ℝ) < δ / 4 := by
    have h1 : (h : ℝ) < δ / (4 * M_slope) :=
      lt_of_lt_of_le hh_lt_hmin (le_trans (min_le_right _ _) (min_le_right _ _))
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_slope)).mp h1
    linarith
  have hp_j : ∀ j : Fin 4, ∃ p : ℝ≥0∞, 0 < p ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {W' : ℝ≥0 → Ω' → ℝ}, IsBM P' W' → (∀ ω, W' 0 ω = 0) →
        p ≤ P' {ω | |W' h ω - slopes j * (h : ℝ)| < (δ / 8) * (h : ℝ) ∧ ∀ s ∈ Icc 0 h, |W' s ω| ≤ δ / 4} :=
    fun j => hh₀_spec j h hh_pos (hh_le_h0 j)
  choose p_step hp_step_pos hp_step_le using hp_j
  let K : ℕ := 4 * N
  let idxOf : ℕ → Fin 4 := fun k => ⟨min (k / N) 3, by omega⟩
  let c₀ : ℝ≥0∞ := ∏ k : Fin K, p_step (idxOf k.1)
  have hc₀_pos : 0 < c₀ :=
    pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => ne_of_gt (hp_step_pos (idxOf k.1)))
  refine ⟨c₀, hc₀_pos, fun {Ω} _ {P} _ {W} hW h0 => ?_⟩
  let tgrid : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * h
  have htgrid_mono : Monotone tgrid := fun _ _ hab =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) zero_le
  have htgrid_add : ∀ k : ℕ, tgrid k + h = tgrid (k + 1) := fun k => by
    ext; simp [tgrid, Nat.cast_add]; ring
  let E : ℕ → Set Ω := fun k =>
    {ω | |W (tgrid (k + 1)) ω - W (tgrid k) ω - slopes (idxOf k) * (h : ℝ)| < (δ / 8) * (h : ℝ) ∧
      ∀ s ∈ Icc (tgrid k) (tgrid (k + 1)), |W s ω - W (tgrid k) ω| ≤ δ / 4}
  have hE_lb : ∀ k < K, p_step (idxOf k) ≤ P (E k) := by
    intro k _
    let W' := fun t ω => W (tgrid k + t) ω - W (tgrid k) ω
    have hW' : IsBM P W' := isBM_shift hW (tgrid k)
    have hW'0 : ∀ ω, W' 0 ω = 0 := fun ω => by simp [W']
    have heq : E k = {ω | |W' h ω - slopes (idxOf k) * (h : ℝ)| < (δ / 8) * (h : ℝ) ∧
        ∀ s ∈ Icc 0 h, |W' s ω| ≤ δ / 4} := by
      ext ω
      simp only [E, W', htgrid_add k, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun s hs => h2 (tgrid k + s) ⟨le_add_right le_rfl, ?_⟩⟩
        rw [← htgrid_add k]; exact add_le_add_right hs.2 _
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun s hs => ?_⟩
        have hs' : s - tgrid k ∈ Icc 0 h := by
          refine ⟨zero_le, ?_⟩
          rw [← NNReal.coe_le_coe, NNReal.coe_sub hs.1]
          have h2' : (s : ℝ) ≤ (tgrid k : ℝ) + (h : ℝ) := by
            have := NNReal.coe_le_coe.mpr hs.2
            rwa [← htgrid_add k, NNReal.coe_add] at this
          linarith
        have hadd : tgrid k + (s - tgrid k) = s := add_tsub_cancel_of_le hs.1
        simpa [hadd] using h2 (s - tgrid k) hs'
    rw [heq]
    exact hp_step_le (idxOf k) hW' hW'0
  have hE_fut : ∀ k, MeasurableSet[future W (tgrid k)] (E k) := by
    intro k
    have h1 : MeasurableSet[future W (tgrid k)]
        {ω | |W (tgrid (k + 1)) ω - W (tgrid k) ω - slopes (idxOf k) * (h : ℝ)| < (δ / 8) * (h : ℝ)} :=
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet.preimage
        (measurable_future_inc W (htgrid_mono (Nat.le_succ k)))
    exact h1.inter (measurableSet_Icc_abs_le_future hW (tgrid k) (tgrid (k + 1))
      (htgrid_mono (Nat.le_succ k)) (δ / 4))
  have hE_filt : ∀ k, MeasurableSet[filt W (tgrid (k + 1))] (E k) := by
    intro k
    have h1 : MeasurableSet[filt W (tgrid (k + 1))]
        {ω | |W (tgrid (k + 1)) ω - W (tgrid k) ω - slopes (idxOf k) * (h : ℝ)| < (δ / 8) * (h : ℝ)} :=
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet.preimage
        ((measurable_filt_eval W le_rfl).sub (measurable_filt_eval W (htgrid_mono (Nat.le_succ k))))
    exact h1.inter (measurableSet_Icc_abs_le_filt hW (tgrid k) (tgrid (k + 1))
      (htgrid_mono (Nat.le_succ k)) (δ / 4))
  have hinter_lb : ∀ m ≤ K, (∏ k : Fin m, p_step (idxOf k.1)) ≤ P (⋂ k : Fin m, E k.1) ∧
      MeasurableSet[filt W (tgrid m)] (⋂ k : Fin m, E k.1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have huniv : (⋂ k : Fin 0, E k.1) = univ := by ext ω; simp
      rw [huniv, measure_univ]
      exact ⟨by simp, MeasurableSet.univ⟩
    | succ m ih =>
      intro hm
      obtain ⟨hlb_prev, hmeas_prev⟩ := ih (Nat.le_of_succ_le hm)
      have heq : (⋂ k : Fin (m + 1), E k.1) = (⋂ k : Fin m, E k.1) ∩ E m := by
        ext ω
        simp only [mem_iInter, mem_inter_iff]
        constructor
        · intro h
          exact ⟨fun k => h ⟨k.1, Nat.lt_succ_of_lt k.2⟩, h ⟨m, Nat.lt_succ_self m⟩⟩
        · rintro ⟨h1, h2⟩ k
          by_cases hk : k.1 < m
          · exact h1 ⟨k.1, hk⟩
          · have : k.1 = m := by omega
            rw [this]; exact h2
      rw [heq]
      have hind := indep_filt_future hW h0 (tgrid m)
      have hmul := (Indep_iff _ _ _).mp hind _ _ hmeas_prev (hE_fut m)
      refine ⟨?_, ?_⟩
      · rw [hmul, Fin.prod_univ_castSucc]
        exact mul_le_mul' hlb_prev (hE_lb m hm)
      · exact (filt_mono W (htgrid_mono (Nat.le_succ m)) _ hmeas_prev).inter (hE_filt m)
  -- Show ⋂ k : Fin K, E k.1 is contained in the tube
  have hsub : (⋂ k : Fin K, E k.1) ⊆ {ω | ∀ t : ℝ≥0, t ≤ 4 → |W t ω - pwLinear4 slopes (t : ℝ)| < δ} := by
    intro ω hω t ht4
    rw [mem_iInter] at hω
    -- First show grid-point drift bound by induction on k ≤ K
    have hcell : ∀ k < K, ((idxOf k).1 : ℝ) ≤ (tgrid k : ℝ) ∧
        (tgrid (k + 1) : ℝ) ≤ ((idxOf k).1 : ℝ) + 1 := by
      intro k hk
      have hdiv_lt : k / N < 4 := Nat.div_lt_of_lt_mul (by omega)
      have hidx : (idxOf k).1 = k / N := by simp [idxOf]; omega
      rw [hidx]
      have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
      have hk1 : (k / N) * N ≤ k := Nat.div_mul_le_self k N
      have hk2 : k + 1 ≤ (k / N + 1) * N := by
        have := Nat.lt_div_mul_add hN_pos (a := k)
        have : k < (k / N) * N + N := by linarith [Nat.div_add_mod k N, Nat.mod_lt k hN_pos]
        nlinarith
      constructor
      · simp only [tgrid, h, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
        rw [mul_one_div, le_div_iff₀ hN0]
        exact_mod_cast hk1
      · simp only [tgrid, h, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
        rw [mul_one_div, div_le_iff₀ hN0]
        exact_mod_cast hk2
    have hgrid_err : ∀ k ≤ K, |W (tgrid k) ω - pwLinear4 slopes (tgrid k : ℝ)| ≤
        (k : ℝ) * ((δ / 8) * (h : ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [tgrid, h0 ω, pwLinear4_zero]
      | succ k ih =>
        intro hk
        have hklt : k < K := hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hEk := (hω ⟨k, hklt⟩).1
        have hcellk := hcell k hklt
        have hle_k : (tgrid k : ℝ) ≤ (tgrid (k + 1) : ℝ) := NNReal.coe_le_coe.mpr (htgrid_mono (Nat.le_succ k))
        have hpw : pwLinear4 slopes (tgrid (k + 1) : ℝ) - pwLinear4 slopes (tgrid k : ℝ) =
            slopes (idxOf k) * (h : ℝ) := by
          rw [pwLinear4_sub_of_mem_unit slopes (idxOf k) hcellk.1 (le_trans hle_k hcellk.2)
            (le_trans hcellk.1 hle_k) hcellk.2]
          congr 1
          have := congrArg NNReal.toReal (htgrid_add k)
          simp only [NNReal.coe_add] at this
          linarith
        have hsplit : W (tgrid (k + 1)) ω - pwLinear4 slopes (tgrid (k + 1) : ℝ) =
            (W (tgrid k) ω - pwLinear4 slopes (tgrid k : ℝ)) +
            (W (tgrid (k + 1)) ω - W (tgrid k) ω - slopes (idxOf k) * (h : ℝ)) := by
          linarith
        rw [hsplit]
        calc |(W (tgrid k) ω - pwLinear4 slopes (tgrid k : ℝ)) +
              (W (tgrid (k + 1)) ω - W (tgrid k) ω - slopes (idxOf k) * (h : ℝ))|
            ≤ |W (tgrid k) ω - pwLinear4 slopes (tgrid k : ℝ)| +
              |W (tgrid (k + 1)) ω - W (tgrid k) ω - slopes (idxOf k) * (h : ℝ)| := abs_add_le _ _
          _ ≤ (k : ℝ) * ((δ / 8) * (h : ℝ)) + (δ / 8) * (h : ℝ) := add_le_add hprev (le_of_lt hEk)
          _ = ((k + 1 : ℕ) : ℝ) * ((δ / 8) * (h : ℝ)) := by push_cast; ring
    have hK_eq : (K : ℝ) * (h : ℝ) = 4 := by
      simp only [K, h, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_ofNat]
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp [hN0]
    have htgridK : tgrid K = 4 := by
      ext; simpa [tgrid, NNReal.coe_mul] using hK_eq
    by_cases ht_eq : t = 4
    · subst ht_eq
      have h1 := hgrid_err K le_rfl
      rw [htgridK] at h1
      have h2 : (K : ℝ) * ((δ / 8) * (h : ℝ)) = δ / 2 := by
        calc (K : ℝ) * ((δ / 8) * (h : ℝ)) = (δ / 8) * ((K : ℝ) * (h : ℝ)) := by ring
          _ = (δ / 8) * 4 := by rw [hK_eq]
          _ = δ / 2 := by ring
      linarith
    · have ht_lt4 : (t : ℝ) < 4 := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne ht4 ht_eq)
      let k : ℕ := ⌊(t : ℝ) * (N : ℝ)⌋₊
      have hk_lt : k < K := by
        have hlt : (t : ℝ) * (N : ℝ) < (K : ℝ) := by
          simp only [K, Nat.cast_mul, Nat.cast_ofNat]
          nlinarith [show (0 : ℝ) < (N : ℝ) by positivity]
        exact (Nat.floor_lt (by positivity)).mpr hlt
      have ht_mem : t ∈ Icc (tgrid k) (tgrid (k + 1)) := by
        have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
        constructor
        · rw [← NNReal.coe_le_coe]
          simp only [tgrid, h, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
          rw [mul_one_div, div_le_iff₀ hN0]
          exact Nat.floor_le (by positivity)
        · rw [← NNReal.coe_le_coe]
          simp only [tgrid, h, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
          rw [mul_one_div, le_div_iff₀ hN0]
          exact le_of_lt (by simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((t : ℝ) * (N : ℝ)))
      have h1 := hgrid_err k (le_of_lt hk_lt)
      have h1_le : (k : ℝ) * ((δ / 8) * (h : ℝ)) ≤ δ / 2 := by
        calc (k : ℝ) * ((δ / 8) * (h : ℝ))
            ≤ (K : ℝ) * ((δ / 8) * (h : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk_lt)) (by positivity)
          _ = (δ / 8) * ((K : ℝ) * (h : ℝ)) := by ring
          _ = δ / 2 := by rw [hK_eq]; ring
      have h2 : |W t ω - W (tgrid k) ω| ≤ δ / 4 := (hω ⟨k, hk_lt⟩).2 t ht_mem
      have hcellk := hcell k hk_lt
      have ht_ge : (tgrid k : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht_mem.1
      have ht_le : (t : ℝ) ≤ (tgrid (k + 1) : ℝ) := NNReal.coe_le_coe.mpr ht_mem.2
      have hpw_diff : |pwLinear4 slopes (t : ℝ) - pwLinear4 slopes (tgrid k : ℝ)| < δ / 4 := by
        rw [pwLinear4_sub_of_mem_unit slopes (idxOf k) hcellk.1 (le_trans (le_trans ht_ge ht_le) hcellk.2)
          (le_trans hcellk.1 ht_ge) (le_trans ht_le hcellk.2), abs_mul]
        have hts_le : |(t : ℝ) - (tgrid k : ℝ)| ≤ (h : ℝ) := by
          rw [abs_of_nonneg (by linarith)]
          have := congrArg NNReal.toReal (htgrid_add k)
          simp only [NNReal.coe_add] at this
          linarith
        calc |slopes (idxOf k)| * |(t : ℝ) - (tgrid k : ℝ)|
            ≤ M_slope * (h : ℝ) := mul_le_mul (hslope_le _) hts_le (abs_nonneg _) (le_of_lt hM_pos)
          _ < δ / 4 := hMh_lt
      have hsplit : W t ω - pwLinear4 slopes (t : ℝ) =
          (W t ω - W (tgrid k) ω) + (W (tgrid k) ω - pwLinear4 slopes (tgrid k : ℝ)) -
          (pwLinear4 slopes (t : ℝ) - pwLinear4 slopes (tgrid k : ℝ)) := by ring
      rw [hsplit]
      have htri1 := abs_sub ((W t ω - W (tgrid k) ω) + (W (tgrid k) ω - pwLinear4 slopes (tgrid k : ℝ)))
        (pwLinear4 slopes (t : ℝ) - pwLinear4 slopes (tgrid k : ℝ))
      have htri2 := abs_add_le (W t ω - W (tgrid k) ω) (W (tgrid k) ω - pwLinear4 slopes (tgrid k : ℝ))
      linarith
  exact le_trans (hinter_lb K le_rfl).1 (measure_mono hsub)


/-! ### Part 2: Deterministic reduction & order-invariant bit sequence -/

/-- The almost-sure path properties of a Brownian path needed for the deterministic reduction. -/
structure GoodPath (g : ℝ≥0 → ℝ) : Prop where
  cont : Continuous g
  unbdd_above : ∀ M : ℕ, ∃ t : ℝ≥0, (M : ℝ) < g t
  unbdd_below : ∀ M : ℕ, ∃ t : ℝ≥0, g t < -(M : ℝ)
  noFlat : ∀ a b : ℝ≥0, a < b → ¬ ∀ t ∈ Icc a b, g t = g a
  denseMax : ∀ a b : ℝ≥0, a < b →
    ∃ u t v : ℝ≥0, a ≤ u ∧ u < t ∧ t < v ∧ v ≤ b ∧ ∀ s ∈ Icc u v, g s ≤ g t
  distinctMax : ∀ (q₁ q₂ q₃ q₄ : ℚ), (0 : ℚ) ≤ q₁ → q₁ ≤ q₂ → q₂ < q₃ → q₃ ≤ q₄ →
    sSup (g '' Icc (Real.toNNReal q₁) (Real.toNNReal q₂)) ≠
    sSup (g '' Icc (Real.toNNReal q₃) (Real.toNNReal q₄))

lemma goodPath_surjective {g : ℝ≥0 → ℝ} (hg : GoodPath g) : Function.Surjective g := by
  intro y
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (-y)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt y
  obtain ⟨t₁, ht₁⟩ := hg.unbdd_below M₁
  obtain ⟨t₂, ht₂⟩ := hg.unbdd_above M₂
  have hy1 : g t₁ ≤ y := by linarith
  have hy2 : y ≤ g t₂ := by linarith
  rcases le_total t₁ t₂ with h12 | h21
  · have hmem := intermediate_value_Icc h12 hg.cont.continuousOn ⟨hy1, hy2⟩
    obtain ⟨t, _, ht⟩ := hmem
    exact ⟨t, ht⟩
  · have hmem := intermediate_value_Icc' h21 hg.cont.continuousOn ⟨hy1, hy2⟩
    obtain ⟨t, _, ht⟩ := hmem
    exact ⟨t, ht⟩

lemma goodPath_unbdd_above_after {g : ℝ≥0 → ℝ} (hg : GoodPath g) (T : ℝ≥0) (y : ℝ) :
    ∃ t : ℝ≥0, T ≤ t ∧ y < g t := by
  have hbdd : BddAbove (g '' Icc 0 T) := (isCompact_Icc.image hg.cont).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨M, hM⟩ := exists_nat_gt (max y B)
  obtain ⟨t, ht⟩ := hg.unbdd_above M
  have hT_le : T ≤ t := by
    by_contra hlt
    have hmem : t ∈ Icc 0 T := ⟨zero_le, le_of_lt (not_le.mp hlt)⟩
    have hle : g t ≤ B := hB ⟨t, hmem, rfl⟩
    linarith [le_max_right y B]
  exact ⟨t, hT_le, lt_of_le_of_lt (le_max_left y B) (lt_trans hM ht)⟩

lemma goodPath_unbdd_below_after {g : ℝ≥0 → ℝ} (hg : GoodPath g) (T : ℝ≥0) (y : ℝ) :
    ∃ t : ℝ≥0, T ≤ t ∧ g t < y := by
  have hbdd : BddBelow (g '' Icc 0 T) := (isCompact_Icc.image hg.cont).bddBelow
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨M, hM⟩ := exists_nat_gt (max (-y) (-B))
  obtain ⟨t, ht⟩ := hg.unbdd_below M
  have hT_le : T ≤ t := by
    by_contra hlt
    have hmem : t ∈ Icc 0 T := ⟨zero_le, le_of_lt (not_le.mp hlt)⟩
    have hge : B ≤ g t := hB ⟨t, hmem, rfl⟩
    linarith [le_max_right (-y) (-B)]
  exact ⟨t, hT_le, by linarith [le_max_left (-y) (-B)]⟩

/-- A continuous injective function on `ℝ` is strictly monotone or strictly antitone. -/
lemma continuous_injective_strictMono_or_strictAnti_real {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hinj : Function.Injective φ) :
    StrictMono φ ∨ StrictAnti φ := by
  rcases lt_or_gt_of_ne (hinj.ne (zero_ne_one : (0 : ℝ) ≠ 1)) with h01 | h01
  · left
    intro a b hab
    by_contra hge
    have hlt : φ b < φ a := lt_of_le_of_ne (not_lt.mp hge) (hinj.ne (ne_of_gt hab))
    -- Interpolate (0, 1) to (a, b) via s ↦ ((1-s)*0 + s*a, (1-s)*1 + s*b)
    let ψ : ℝ → ℝ := fun s => φ ((1 - s) * 1 + s * b) - φ ((1 - s) * 0 + s * a)
    have hψ_cont : Continuous ψ := by
      unfold ψ; fun_prop
    have hψ0 : 0 < ψ 0 := by simp [ψ]; linarith
    have hψ1 : ψ 1 < 0 := by simp [ψ]; linarith
    have hmem := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hψ_cont.continuousOn
      ⟨le_of_lt hψ1, le_of_lt hψ0⟩
    obtain ⟨s, hs, hψs⟩ := hmem
    have heq_φ : φ ((1 - s) * 1 + s * b) = φ ((1 - s) * 0 + s * a) := sub_eq_zero.mp hψs
    have heq := hinj heq_φ
    have h1 : (1 - s) * 0 + s * a < (1 - s) * 1 + s * b := by
      have hs0 : 0 ≤ s := hs.1
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      by_cases hsz : s = 0
      · subst hsz; norm_num
      · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
        nlinarith
    linarith
  · right
    intro a b hab
    by_contra hle
    have hgt : φ a < φ b := lt_of_le_of_ne (not_lt.mp hle) (hinj.ne (ne_of_lt hab))
    let ψ : ℝ → ℝ := fun s => φ ((1 - s) * 1 + s * b) - φ ((1 - s) * 0 + s * a)
    have hψ_cont : Continuous ψ := by
      unfold ψ; fun_prop
    have hψ0 : ψ 0 < 0 := by simp [ψ]; linarith
    have hψ1 : 0 < ψ 1 := by simp [ψ]; linarith
    have hmem := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hψ_cont.continuousOn
      ⟨le_of_lt hψ0, le_of_lt hψ1⟩
    obtain ⟨s, hs, hψs⟩ := hmem
    have heq_φ : φ ((1 - s) * 1 + s * b) = φ ((1 - s) * 0 + s * a) := sub_eq_zero.mp hψs
    have heq := hinj heq_φ
    have h1 : (1 - s) * 0 + s * a < (1 - s) * 1 + s * b := by
      have hs0 : 0 ≤ s := hs.1
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      by_cases hsz : s = 0
      · subst hsz; norm_num
      · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
        nlinarith
    linarith

/-- A continuous injective function on `ℝ≥0` is strictly monotone or strictly antitone. -/
lemma continuous_injective_strictMono_or_strictAnti_nnreal {f : ℝ≥0 → ℝ≥0}
    (hcont : Continuous f) (hinj : Function.Injective f) :
    StrictMono f ∨ StrictAnti f := by
  let g : ℝ → ℝ := fun x => (f (Real.toNNReal x) : ℝ)
  have hg_cont : Continuous g := continuous_subtype_val.comp (hcont.comp continuous_real_toNNReal)
  rcases lt_or_gt_of_ne (hinj.ne (zero_ne_one : (0 : ℝ≥0) ≠ 1)) with h01 | h01
  · left
    intro a b hab
    by_contra hge
    have hlt : (f b : ℝ) < (f a : ℝ) :=
      NNReal.coe_lt_coe.mpr (lt_of_le_of_ne (not_lt.mp hge) (hinj.ne (ne_of_gt hab)))
    let ψ : ℝ → ℝ := fun s =>
      g ((1 - s) * 1 + s * (b : ℝ)) - g ((1 - s) * 0 + s * (a : ℝ))
    have hψ_cont : Continuous ψ := by unfold ψ; fun_prop
    have hψ0 : 0 < ψ 0 := by simp [ψ, g, NNReal.coe_lt_coe.mpr h01]
    have hψ1 : ψ 1 < 0 := by
      simp [ψ, g, Real.toNNReal_coe]; linarith
    obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
      hψ_cont.continuousOn ⟨le_of_lt hψ1, le_of_lt hψ0⟩
    have hnn1 : 0 ≤ (1 - s) * 1 + s * (b : ℝ) := by nlinarith [hs.1, hs.2, b.2]
    have hnn2 : 0 ≤ (1 - s) * 0 + s * (a : ℝ) := by nlinarith [hs.1, a.2]
    have heq_f : f (Real.toNNReal ((1 - s) * 1 + s * (b : ℝ))) =
        f (Real.toNNReal ((1 - s) * 0 + s * (a : ℝ))) := by
      exact NNReal.coe_injective (sub_eq_zero.mp hψs)
    have heq_t := congrArg NNReal.toReal (hinj heq_f)
    rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2] at heq_t
    have h1 : (1 - s) * 0 + s * (a : ℝ) < (1 - s) * 1 + s * (b : ℝ) := by
      by_cases hsz : s = 0
      · subst hsz; norm_num
      · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hsz)
        nlinarith [hs.2, NNReal.coe_lt_coe.mpr hab]
    linarith
  · right
    intro a b hab
    by_contra hle
    have hgt : (f a : ℝ) < (f b : ℝ) :=
      NNReal.coe_lt_coe.mpr (lt_of_le_of_ne (not_lt.mp hle) (hinj.ne (ne_of_lt hab)))
    let ψ : ℝ → ℝ := fun s =>
      g ((1 - s) * 1 + s * (b : ℝ)) - g ((1 - s) * 0 + s * (a : ℝ))
    have hψ_cont : Continuous ψ := by unfold ψ; fun_prop
    have hψ0 : ψ 0 < 0 := by simp [ψ, g, NNReal.coe_lt_coe.mpr h01]
    have hψ1 : 0 < ψ 1 := by
      simp [ψ, g, Real.toNNReal_coe]; linarith
    obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hψ_cont.continuousOn ⟨le_of_lt hψ0, le_of_lt hψ1⟩
    have hnn1 : 0 ≤ (1 - s) * 1 + s * (b : ℝ) := by nlinarith [hs.1, hs.2, b.2]
    have hnn2 : 0 ≤ (1 - s) * 0 + s * (a : ℝ) := by nlinarith [hs.1, a.2]
    have heq_f : f (Real.toNNReal ((1 - s) * 1 + s * (b : ℝ))) =
        f (Real.toNNReal ((1 - s) * 0 + s * (a : ℝ))) := by
      exact NNReal.coe_injective (sub_eq_zero.mp hψs)
    have heq_t := congrArg NNReal.toReal (hinj heq_f)
    rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2] at heq_t
    have h1 : (1 - s) * 0 + s * (a : ℝ) < (1 - s) * 1 + s * (b : ℝ) := by
      by_cases hsz : s = 0
      · subst hsz; norm_num
      · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hsz)
        nlinarith [hs.2, NNReal.coe_lt_coe.mpr hab]
    linarith

/-- Core deterministic theorem: any continuous level-set reduction between two good paths
must be a strictly increasing time reparametrization `f` (tending to `∞`) paired with a
strictly increasing value reparametrization `φ` (after possibly negating `g₂`). -/
lemma exists_strictMono_conj {g₁ g₂ : ℝ≥0 → ℝ}
    (hg₁ : GoodPath g₁) (hg₂ : GoodPath g₂) (hg₂_neg : GoodPath (fun t => -g₂ t))
    {f : ℝ≥0 → ℝ≥0} (hf_cont : Continuous f)
    (hred : ∀ t s : ℝ≥0, g₁ t = g₁ s ↔ g₂ (f t) = g₂ (f s)) :
    ∃ (flip : Bool) (φ : ℝ → ℝ),
      StrictMono f ∧ Tendsto f atTop atTop ∧ StrictMono φ ∧ Continuous φ ∧
      ∀ t : ℝ≥0, (if flip then -g₂ (f t) else g₂ (f t)) = φ (g₁ t) := by
  have hsurj := goodPath_surjective hg₁
  let φ₀ : ℝ → ℝ := fun x => g₂ (f (Classical.choose (hsurj x)))
  have hφ₀_eq : ∀ t : ℝ≥0, g₂ (f t) = φ₀ (g₁ t) := by
    intro t
    exact (hred t (Classical.choose (hsurj (g₁ t)))).mp (Classical.choose_spec (hsurj (g₁ t))).symm
  have hφ₀_inj : Function.Injective φ₀ := by
    intro x y hxy
    have hx := Classical.choose_spec (hsurj x)
    have hy := Classical.choose_spec (hsurj y)
    rw [← hx, ← hy]
    exact (hred _ _).mpr hxy
  have hφ₀_cont : Continuous φ₀ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨t_lo, _, ht_lo⟩ := goodPath_unbdd_below_after hg₁ 0 (x₀ - 1)
    obtain ⟨t_hi, _, ht_hi⟩ := goodPath_unbdd_above_after hg₁ 0 (x₀ + 1)
    let T : ℝ≥0 := max t_lo t_hi
    have hcov : Icc (x₀ - 1) (x₀ + 1) ⊆ g₁ '' Icc 0 T := by
      intro y hy
      have h1 : g₁ t_lo ≤ y := by linarith [hy.1]
      have h2 : y ≤ g₁ t_hi := by linarith [hy.2]
      rcases le_total t_lo t_hi with hle | hle
      · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hle hg₁.cont.continuousOn ⟨h1, h2⟩
        exact ⟨t, ⟨zero_le, le_trans ht.2 (le_max_right _ _)⟩, hgt⟩
      · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hle hg₁.cont.continuousOn ⟨h1, h2⟩
        exact ⟨t, ⟨zero_le, le_trans ht.2 (le_max_left _ _)⟩, hgt⟩
    have hcont_on : ContinuousOn φ₀ (Icc (x₀ - 1) (x₀ + 1)) := by
      rw [continuousOn_iff_isClosed]
      intro F hF
      have hpre : φ₀ ⁻¹' F ∩ Icc (x₀ - 1) (x₀ + 1) =
          g₁ '' ((g₂ ∘ f) ⁻¹' F ∩ Icc 0 T) ∩ Icc (x₀ - 1) (x₀ + 1) := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_image, Function.comp_apply]
        constructor
        · rintro ⟨hyF, hyI⟩
          obtain ⟨t, ht, rfl⟩ := hcov hyI
          exact ⟨⟨t, ⟨by rwa [hφ₀_eq t], ht⟩, rfl⟩, hyI⟩
        · rintro ⟨⟨t, ⟨htF, _⟩, rfl⟩, hyI⟩
          exact ⟨by rwa [← hφ₀_eq t], hyI⟩
      rw [hpre]
      have hcomp : IsCompact ((g₂ ∘ f) ⁻¹' F ∩ Icc 0 T) :=
        isCompact_Icc.inter_left (hF.preimage (hg₂.cont.comp hf_cont))
      exact ⟨_, (hcomp.image hg₁.cont).isClosed, rfl⟩
    exact hcont_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hmono_or := continuous_injective_strictMono_or_strictAnti_real hφ₀_cont hφ₀_inj
  -- Package sign flip so we work with a single strictly increasing φ and good path g₂'
  have hmain : ∀ (g₂' : ℝ≥0 → ℝ) (φ : ℝ → ℝ),
      GoodPath g₂' → StrictMono φ → Continuous φ → (∀ t, g₂' (f t) = φ (g₁ t)) →
      StrictMono f ∧ Tendsto f atTop atTop := by
    intro g₂' φ hg₂' hφ_mono hφ_cont hconj
    -- Step 1: f is not constant on any nondegenerate interval
    have hf_noFlat : ∀ a b : ℝ≥0, a < b → ¬ ∀ t ∈ Icc a b, f t = f a := by
      intro a b hab hflat
      apply hg₁.noFlat a b hab
      intro t ht
      apply hφ_mono.injective
      rw [← hconj t, ← hconj a, hflat t ht]
    -- Step 2: any interior local max s0 ≠ f 0 of g₂' has at most one preimage under f
    have huniq_pre : ∀ (u s0 v : ℝ≥0), u < s0 → s0 < v → s0 ≠ f 0 →
        (∀ s ∈ Icc u v, g₂' s ≤ g₂' s0) →
        ∀ t₁ t₂ : ℝ≥0, f t₁ = s0 → f t₂ = s0 → t₁ = t₂ := by
      intro u s0 v hus hsv hsne hmax t₁ t₂ ht₁ ht₂
      by_contra hne
      -- WLOG t₁ < t₂
      have hpair : ∀ a b : ℝ≥0, a < b → f a = s0 → f b = s0 → False := by
        intro a b hab hfa hfb
        have ha0 : 0 < a := pos_iff_ne_zero.mpr fun h => hsne (by rw [← hfa, h])
        have hb0 : 0 < b := lt_trans ha0 hab
        have hopen_uv : Ioo u v ∈ 𝓝 s0 := Ioo_mem_nhds hus hsv
        have ha_nhds : f ⁻¹' Ioo u v ∈ 𝓝 a := hf_cont.continuousAt (by rwa [hfa])
        have hb_nhds : f ⁻¹' Ioo u v ∈ 𝓝 b := hf_cont.continuousAt (by rwa [hfb])
        obtain ⟨δa, hδa, hball_a⟩ := Metric.mem_nhds_iff.mp ha_nhds
        obtain ⟨δb, hδb, hball_b⟩ := Metric.mem_nhds_iff.mp hb_nhds
        let d : ℝ := min (min δa δb) (min (a : ℝ) (((b : ℝ) - (a : ℝ)) / 2)) / 2
        have hd_pos : 0 < d := by
          have : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
          have : 0 < (a : ℝ) := ha0
          positivity
        obtain ⟨q₁, hq1_lo, hq1_hi⟩ := exists_rat_btwn (show (a : ℝ) - d < (a : ℝ) by linarith)
        obtain ⟨q₂, hq2_lo, hq2_hi⟩ := exists_rat_btwn (show (a : ℝ) < (a : ℝ) + d by linarith)
        obtain ⟨q₃, hq3_lo, hq3_hi⟩ := exists_rat_btwn (show (b : ℝ) - d < (b : ℝ) by linarith)
        obtain ⟨q₄, hq4_lo, hq4_hi⟩ := exists_rat_btwn (show (b : ℝ) < (b : ℝ) + d by linarith)
        have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := by
          have : d ≤ (a : ℝ) / 2 := by
            dsimp [d]
            have := min_le_right (min δa δb) (min (a : ℝ) (((b : ℝ) - (a : ℝ)) / 2))
            have := le_trans this (min_le_left _ _)
            linarith
          linarith
        have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans hq1_r (le_of_lt (lt_trans hq1_hi hq2_lo))
        have hq3_r : (0 : ℝ) ≤ (q₃ : ℝ) := by
          have hd_half : d ≤ ((b : ℝ) - (a : ℝ)) / 4 := by
            dsimp [d]
            have := min_le_right (min δa δb) (min (a : ℝ) (((b : ℝ) - (a : ℝ)) / 2))
            have := le_trans this (min_le_right _ _)
            linarith
          linarith [a.2]
        have hq4_r : (0 : ℝ) ≤ (q₄ : ℝ) := le_trans hq3_r (le_of_lt (lt_trans hq3_hi hq4_lo))
        have hq1_nn : (0 : ℚ) ≤ q₁ := by exact_mod_cast hq1_r
        have hq12 : q₁ ≤ q₂ := by exact_mod_cast le_of_lt (lt_trans hq1_hi hq2_lo)
        have hq23 : q₂ < q₃ := by
          have hd_half : d ≤ ((b : ℝ) - (a : ℝ)) / 4 := by
            dsimp [d]
            have := min_le_right (min δa δb) (min (a : ℝ) (((b : ℝ) - (a : ℝ)) / 2))
            have := le_trans this (min_le_right _ _)
            linarith
          exact_mod_cast (show (q₂ : ℝ) < (q₃ : ℝ) by linarith)
        have hq34 : q₃ ≤ q₄ := by exact_mod_cast le_of_lt (lt_trans hq3_hi hq4_lo)
        have ha_mem : a ∈ Icc (Real.toNNReal q₁) (Real.toNNReal q₂) := by
          constructor
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r]; exact le_of_lt hq1_hi
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq2_r]; exact le_of_lt hq2_lo
        have hb_mem : b ∈ Icc (Real.toNNReal q₃) (Real.toNNReal q₄) := by
          constructor
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq3_r]; exact le_of_lt hq3_hi
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq4_r]; exact le_of_lt hq4_lo
        have ha_max : sSup (g₁ '' Icc (Real.toNNReal q₁) (Real.toNNReal q₂)) = g₁ a := by
          apply le_antisymm
          · refine csSup_le ⟨g₁ a, a, ha_mem, rfl⟩ ?_
            rintro _ ⟨t, ht, rfl⟩
            have hdt : dist t a < δa := by
              rw [NNReal.dist_eq, abs_lt]
              have h1 : (q₁ : ℝ) ≤ (t : ℝ) := by
                have := NNReal.coe_le_coe.mpr ht.1; rwa [Real.coe_toNNReal _ hq1_r] at this
              have h2 : (t : ℝ) ≤ (q₂ : ℝ) := by
                have := NNReal.coe_le_coe.mpr ht.2; rwa [Real.coe_toNNReal _ hq2_r] at this
              have hd_da : d < δa := by
                dsimp [d]
                have := le_trans (min_le_left (min δa δb) (min (a : ℝ) (((b : ℝ) - (a : ℝ)) / 2)))
                  (min_le_left δa δb)
                linarith
              constructor <;> linarith
            have hft : f t ∈ Ioo u v := hball_a hdt
            have hle_g2 : g₂' (f t) ≤ g₂' (f a) := by
              rw [hfa]; exact hmax (f t) (Ioo_subset_Icc_self hft)
            rw [hconj t, hconj a] at hle_g2
            exact hφ_mono.le_iff_le.mp hle_g2
          · exact le_csSup (isCompact_Icc.image hg₁.cont).bddAbove ⟨a, ha_mem, rfl⟩
        have hb_max : sSup (g₁ '' Icc (Real.toNNReal q₃) (Real.toNNReal q₄)) = g₁ b := by
          apply le_antisymm
          · refine csSup_le ⟨g₁ b, b, hb_mem, rfl⟩ ?_
            rintro _ ⟨t, ht, rfl⟩
            have hdt : dist t b < δb := by
              rw [NNReal.dist_eq, abs_lt]
              have h1 : (q₃ : ℝ) ≤ (t : ℝ) := by
                have := NNReal.coe_le_coe.mpr ht.1; rwa [Real.coe_toNNReal _ hq3_r] at this
              have h2 : (t : ℝ) ≤ (q₄ : ℝ) := by
                have := NNReal.coe_le_coe.mpr ht.2; rwa [Real.coe_toNNReal _ hq4_r] at this
              have hd_db : d < δb := by
                dsimp [d]
                have := le_trans (min_le_left (min δa δb) (min (a : ℝ) (((b : ℝ) - (a : ℝ)) / 2)))
                  (min_le_right δa δb)
                linarith
              constructor <;> linarith
            have hft : f t ∈ Ioo u v := hball_b hdt
            have hle_g2 : g₂' (f t) ≤ g₂' (f b) := by
              rw [hfb]; exact hmax (f t) (Ioo_subset_Icc_self hft)
            rw [hconj t, hconj b] at hle_g2
            exact hφ_mono.le_iff_le.mp hle_g2
          · exact le_csSup (isCompact_Icc.image hg₁.cont).bddAbove ⟨b, hb_mem, rfl⟩
        have hga_gb : g₁ a = g₁ b := hφ_mono.injective (by rw [← hconj a, ← hconj b, hfa, hfb])
        exact hg₁.distinctMax q₁ q₂ q₃ q₄ hq1_nn hq12 hq23 hq34 (by rw [ha_max, hb_max, hga_gb])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair t₁ t₂ hlt ht₁ ht₂
      · exact hpair t₂ t₁ hgt ht₂ ht₁
    -- Step 3: f is injective
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ hft
      by_contra hne
      have hpair : ∀ a b : ℝ≥0, a < b → f a = f b → False := by
        intro a b hab hfab
        obtain ⟨tmax, htmax_mem, htmax⟩ :=
          isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, le_of_lt hab⟩ hf_cont.continuousOn
        obtain ⟨tmin, htmin_mem, htmin⟩ :=
          isCompact_Icc.exists_isMinOn ⟨a, le_rfl, le_of_lt hab⟩ hf_cont.continuousOn
        have hlt_mm : f tmin < f tmax := by
          rcases eq_or_lt_of_le (show f tmin ≤ f tmax from htmax htmin_mem) with heq | hlt
          · exfalso
            apply hf_noFlat a b hab
            intro t ht
            have h1 : f tmin ≤ f t := htmin ht
            have h2 : f t ≤ f tmax := htmax ht
            have h3 : f tmin ≤ f a := htmin ⟨le_rfl, le_of_lt hab⟩
            have h4 : f a ≤ f tmax := htmax ⟨le_rfl, le_of_lt hab⟩
            exact le_antisymm (le_trans h2 (heq ▸ h3)) (le_trans (heq ▸ h4) h1)
          · exact hlt
        -- Either f a < f tmax or f tmin < f a; in either case get an open interval (lo, hi) hit twice
        have htwice : ∃ lo hi : ℝ≥0, lo < hi ∧
            ∀ s ∈ Ioo lo hi, ∃ x y : ℝ≥0, x < y ∧ f x = s ∧ f y = s := by
          by_cases h1 : f a < f tmax
          · refine ⟨f a, f tmax, h1, fun s hs => ?_⟩
            have hlt_at : a < tmax := lt_of_le_of_ne htmax_mem.1 (fun h => by subst h; exact lt_irrefl _ h1)
            have hlt_tb : tmax < b := lt_of_le_of_ne htmax_mem.2 (fun h => by subst h; rw [hfab] at h1; exact lt_irrefl _ h1)
            obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (le_of_lt hlt_at) hf_cont.continuousOn
              ⟨le_of_lt hs.1, le_of_lt hs.2⟩
            obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' (le_of_lt hlt_tb) hf_cont.continuousOn
              ⟨by rw [← hfab]; exact le_of_lt hs.1, le_of_lt hs.2⟩
            have hx_lt : x < tmax := lt_of_le_of_ne hx.2 fun h => by subst h; exact ne_of_lt hs.2 hfx.symm
            have hy_gt : tmax < y := lt_of_le_of_ne hy.1 fun h => by subst h; exact ne_of_lt hs.2 hfy.symm
            exact ⟨x, y, lt_trans hx_lt hy_gt, hfx, hfy⟩
          · have h2 : f tmin < f a := lt_of_lt_of_le hlt_mm (not_lt.mp h1)
            refine ⟨f tmin, f a, h2, fun s hs => ?_⟩
            have hlt_at : a < tmin := lt_of_le_of_ne htmin_mem.1 (fun h => by subst h; exact lt_irrefl _ h2)
            have hlt_tb : tmin < b := lt_of_le_of_ne htmin_mem.2 (fun h => by subst h; rw [hfab] at h2; exact lt_irrefl _ h2)
            obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (le_of_lt hlt_at) hf_cont.continuousOn
              ⟨le_of_lt hs.1, le_of_lt hs.2⟩
            obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc (le_of_lt hlt_tb) hf_cont.continuousOn
              ⟨le_of_lt hs.1, by rw [← hfab]; exact le_of_lt hs.2⟩
            have hx_lt : x < tmin := lt_of_le_of_ne hx.2 fun h => by subst h; exact ne_of_gt hs.1 hfx.symm
            have hy_gt : tmin < y := lt_of_le_of_ne hy.1 fun h => by subst h; exact ne_of_gt hs.1 hfy.symm
            exact ⟨x, y, lt_trans hx_lt hy_gt, hfx, hfy⟩
        obtain ⟨lo, hi, hlohi, hhit⟩ := htwice
        -- Pick subinterval (lo', hi') ⊆ (lo, hi) avoiding f 0
        have hsub_avoid : ∃ lo' hi' : ℝ≥0, lo ≤ lo' ∧ lo' < hi' ∧ hi' ≤ hi ∧ f 0 ∉ Ioo lo' hi' := by
          by_cases hmem0 : f 0 ∈ Ioo lo hi
          · exact ⟨lo, f 0, le_rfl, hmem0.1, le_of_lt hmem0.2, fun h => lt_irrefl _ h.2⟩
          · exact ⟨lo, hi, le_rfl, hlohi, le_rfl, hmem0⟩
        obtain ⟨lo', hi', hlo_le, hlohi', hhi_le, havoid⟩ := hsub_avoid
        obtain ⟨u, s0, v, hlu, hus, hsv, hvh, hmax⟩ := hg₂'.denseMax lo' hi' hlohi'
        have hs_mem' : s0 ∈ Ioo lo' hi' := ⟨lt_of_le_of_lt hlu hus, lt_of_lt_of_le hsv hvh⟩
        have hs_mem : s0 ∈ Ioo lo hi := ⟨lt_of_le_of_lt hlo_le hs_mem'.1, lt_of_lt_of_le hs_mem'.2 hhi_le⟩
        have hs_ne0 : s0 ≠ f 0 := fun h => havoid (h ▸ hs_mem')
        obtain ⟨x, y, hxy, hfx, hfy⟩ := hhit s0 hs_mem
        exact ne_of_lt hxy (huniq_pre u s0 v hus hsv hs_ne0 hmax x y hfx hfy)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair t₁ t₂ hlt hft
      · exact hpair t₂ t₁ hgt hft.symm
    -- Step 4: f is strictly increasing and tends to +∞
    have hno_lim : ¬ ∃ L : ℝ≥0, Tendsto f atTop (𝓝 L) := by
      rintro ⟨L, hL⟩
      have hlim : Tendsto (fun t => φ (g₁ t)) atTop (𝓝 (g₂' L)) := by
        have hcomp : g₂' ∘ f = fun t => φ (g₁ t) := funext hconj
        have := (hg₂'.cont.tendsto L).comp hL
        rwa [hcomp] at this
      have h01 : φ 0 < φ 1 := hφ_mono zero_lt_one
      let δ : ℝ := (φ 1 - φ 0) / 3
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim δ hδ
      obtain ⟨t₁, ht₁_ge, ht₁_gt⟩ := goodPath_unbdd_above_after hg₁ T 1
      obtain ⟨t₂, ht₂_ge, ht₂_lt⟩ := goodPath_unbdd_below_after hg₁ T 0
      have hd1 : |φ (g₁ t₁) - g₂' L| < δ := by simpa [Real.dist_eq] using hT t₁ ht₁_ge
      have hd2 : |φ (g₁ t₂) - g₂' L| < δ := by simpa [Real.dist_eq] using hT t₂ ht₂_ge
      have h1 : φ 1 < φ (g₁ t₁) := hφ_mono ht₁_gt
      have h2 : φ (g₁ t₂) < φ 0 := hφ_mono ht₂_lt
      dsimp [δ] at hd1 hd2
      linarith [(abs_lt.mp hd1).2, (abs_lt.mp hd2).1]
    rcases continuous_injective_strictMono_or_strictAnti_nnreal hf_cont hf_inj with hf_mono | hf_anti
    · refine ⟨hf_mono, ?_⟩
      by_contra hnot
      -- A monotone function on ℝ≥0 that doesn't tend to atTop is bounded above, hence converges!
      have hbdd : BddAbove (range f) := by
        rw [tendsto_atTop_atTop] at hnot
        push Not at hnot
        obtain ⟨B, hB⟩ := hnot
        refine ⟨B, ?_⟩
        rintro _ ⟨t, rfl⟩
        obtain ⟨t', ht'ge, ht'lt⟩ := hB t
        exact le_trans (hf_mono.monotone ht'ge) (le_of_lt ht'lt)
      exact hno_lim ⟨sSup (range f), tendsto_atTop_ciSup hf_mono.monotone hbdd⟩
    · exfalso
      have hbdd : BddBelow (range f) := ⟨0, fun _ _ => zero_le⟩
      exact hno_lim ⟨sInf (range f), tendsto_atTop_ciInf hf_anti.antitone hbdd⟩
  rcases hmono_or with hmono | hanti
  · obtain ⟨hf_m, hf_t⟩ := hmain g₂ φ₀ hg₂ hmono hφ₀_cont hφ₀_eq
    exact ⟨false, φ₀, hf_m, hf_t, hmono, hφ₀_cont, fun t => by simp [hφ₀_eq t]⟩
  · have hmono' : StrictMono (fun x => -φ₀ x) := fun _ _ h => neg_lt_neg (hanti h)
    obtain ⟨hf_m, hf_t⟩ := hmain (fun t => -g₂ t) (fun x => -φ₀ x) hg₂_neg hmono' hφ₀_cont.neg
      (fun t => by simp [hφ₀_eq t])
    exact ⟨true, fun x => -φ₀ x, hf_m, hf_t, hmono', hφ₀_cont.neg, fun t => by simp [hφ₀_eq t]⟩

/-! ### Order-invariant hitting times and bit-sequence recursion -/

noncomputable def hitBelow (g : ℝ≥0 → ℝ) (t : ℝ≥0) (lo : ℝ) : ℝ≥0 :=
  sInf {s : ℝ≥0 | t ≤ s ∧ g s ≤ lo}

noncomputable def hitAbove (g : ℝ≥0 → ℝ) (t : ℝ≥0) (hi : ℝ) : ℝ≥0 :=
  sInf {s : ℝ≥0 | t ≤ s ∧ hi ≤ g s}

noncomputable def hitExit (g : ℝ≥0 → ℝ) (t : ℝ≥0) (lo hi : ℝ) : ℝ≥0 :=
  sInf {s : ℝ≥0 | t ≤ s ∧ (g s ≤ lo ∨ hi ≤ g s)}

lemma hitBelow_spec {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) (lo : ℝ)
    (hne : {s : ℝ≥0 | t ≤ s ∧ g s ≤ lo}.Nonempty) :
    t ≤ hitBelow g t lo ∧ g (hitBelow g t lo) ≤ lo ∧
      ∀ s : ℝ≥0, t ≤ s → s < hitBelow g t lo → lo < g s := by
  have hcl : IsClosed {s : ℝ≥0 | t ≤ s ∧ g s ≤ lo} :=
    isClosed_Ici.inter (isClosed_le hg continuous_const)
  have hmem : hitBelow g t lo ∈ {s : ℝ≥0 | t ≤ s ∧ g s ≤ lo} :=
    hcl.csInf_mem hne ⟨0, fun _ _ => zero_le⟩
  refine ⟨hmem.1, hmem.2, fun s hts hslt => ?_⟩
  by_contra hle
  have hle' : hitBelow g t lo ≤ s := csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hts, not_lt.mp hle⟩
  exact not_lt_of_ge hle' hslt

lemma hitAbove_spec {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) (hi : ℝ)
    (hne : {s : ℝ≥0 | t ≤ s ∧ hi ≤ g s}.Nonempty) :
    t ≤ hitAbove g t hi ∧ hi ≤ g (hitAbove g t hi) ∧
      ∀ s : ℝ≥0, t ≤ s → s < hitAbove g t hi → g s < hi := by
  have hcl : IsClosed {s : ℝ≥0 | t ≤ s ∧ hi ≤ g s} :=
    isClosed_Ici.inter (isClosed_le continuous_const hg)
  have hmem : hitAbove g t hi ∈ {s : ℝ≥0 | t ≤ s ∧ hi ≤ g s} :=
    hcl.csInf_mem hne ⟨0, fun _ _ => zero_le⟩
  refine ⟨hmem.1, hmem.2, fun s hts hslt => ?_⟩
  by_contra hge
  have hle' : hitAbove g t hi ≤ s := csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hts, not_lt.mp hge⟩
  exact not_lt_of_ge hle' hslt

lemma hitExit_spec {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) (lo hi : ℝ)
    (hne : {s : ℝ≥0 | t ≤ s ∧ (g s ≤ lo ∨ hi ≤ g s)}.Nonempty) :
    t ≤ hitExit g t lo hi ∧ (g (hitExit g t lo hi) ≤ lo ∨ hi ≤ g (hitExit g t lo hi)) ∧
      ∀ s : ℝ≥0, t ≤ s → s < hitExit g t lo hi → lo < g s ∧ g s < hi := by
  have hcl : IsClosed {s : ℝ≥0 | t ≤ s ∧ (g s ≤ lo ∨ hi ≤ g s)} :=
    isClosed_Ici.inter ((isClosed_le hg continuous_const).union (isClosed_le continuous_const hg))
  have hmem : hitExit g t lo hi ∈ {s : ℝ≥0 | t ≤ s ∧ (g s ≤ lo ∨ hi ≤ g s)} :=
    hcl.csInf_mem hne ⟨0, fun _ _ => zero_le⟩
  refine ⟨hmem.1, hmem.2, fun s hts hslt => ?_⟩
  constructor
  · by_contra hle
    have hle' : hitExit g t lo hi ≤ s := csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hts, Or.inl (not_lt.mp hle)⟩
    exact not_lt_of_ge hle' hslt
  · by_contra hge
    have hle' : hitExit g t lo hi ≤ s := csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hts, Or.inr (not_lt.mp hge)⟩
    exact not_lt_of_ge hle' hslt

lemma hitBelow_eq_of_gt {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) (lo : ℝ)
    (hgt : lo < g t) (hne : {s : ℝ≥0 | t ≤ s ∧ g s ≤ lo}.Nonempty) :
    g (hitBelow g t lo) = lo := by
  obtain ⟨ht, hle, hstrict⟩ := hitBelow_spec hg t lo hne
  have hlt : t < hitBelow g t lo := lt_of_le_of_ne ht fun h => by rw [← h] at hle; linarith
  by_contra hne_lo
  have hlt_lo : g (hitBelow g t lo) < lo := lt_of_le_of_ne hle hne_lo
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (le_of_lt hlt) hg.continuousOn
    ⟨le_of_lt hlt_lo, le_of_lt hgt⟩
  have hslt : s < hitBelow g t lo := lt_of_le_of_ne hs.2 fun h => by subst h; linarith
  linarith [hstrict s hs.1 hslt]

lemma hitAbove_eq_of_lt {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) (hi : ℝ)
    (hlt_g : g t < hi) (hne : {s : ℝ≥0 | t ≤ s ∧ hi ≤ g s}.Nonempty) :
    g (hitAbove g t hi) = hi := by
  obtain ⟨ht, hge, hstrict⟩ := hitAbove_spec hg t hi hne
  have hlt : t < hitAbove g t hi := lt_of_le_of_ne ht fun h => by rw [← h] at hge; linarith
  by_contra hne_hi
  have hgt_hi : hi < g (hitAbove g t hi) := lt_of_le_of_ne hge (Ne.symm hne_hi)
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (le_of_lt hlt) hg.continuousOn
    ⟨le_of_lt hlt_g, le_of_lt hgt_hi⟩
  have hslt : s < hitAbove g t hi := lt_of_le_of_ne hs.2 fun h => by subst h; linarith
  linarith [hstrict s hs.1 hslt]

/-- Order-invariance of `hitBelow`, `hitAbove`, `hitExit`, `sInf`, `sSup` under `(f, φ)`. -/
lemma hitBelow_conj {g₁ g₂ : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0} {φ : ℝ → ℝ}
    (hg₁ : GoodPath g₁) (hf_cont : Continuous f) (hf_mono : StrictMono f)
    (hf_top : Tendsto f atTop atTop) (hφ_mono : StrictMono φ)
    (hconj : ∀ t, g₂ (f t) = φ (g₁ t)) (t : ℝ≥0) (lo : ℝ) :
    hitBelow g₂ (f t) (φ lo) = f (hitBelow g₁ t lo) := by
  have hne₁ : {s : ℝ≥0 | t ≤ s ∧ g₁ s ≤ lo}.Nonempty := by
    obtain ⟨s, hts, hs⟩ := goodPath_unbdd_below_after hg₁ t lo
    exact ⟨s, hts, le_of_lt hs⟩
  have hspec₁ := hitBelow_spec hg₁.cont t lo hne₁
  have hmem₂ : f (hitBelow g₁ t lo) ∈ {s : ℝ≥0 | f t ≤ s ∧ g₂ s ≤ φ lo} := by
    refine ⟨hf_mono.monotone hspec₁.1, ?_⟩
    rw [hconj]; exact hφ_mono.monotone hspec₁.2.1
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ _ => zero_le⟩ hmem₂
  · refine le_csInf ⟨f (hitBelow g₁ t lo), hmem₂⟩ ?_
    rintro s ⟨hfts, hgs⟩
    -- Since f is continuous, StrictMono, Tendsto atTop, range f = Ici (f 0) ⊇ Ici (f t)
    have hs_range : s ∈ range f := by
      obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hf_top s)
      obtain ⟨u, _, hfu⟩ := intermediate_value_Icc (zero_le) hf_cont.continuousOn
        ⟨le_trans (hf_mono.monotone (zero_le)) hfts, hT T le_rfl⟩
      exact ⟨u, hfu⟩
    obtain ⟨u, rfl⟩ := hs_range
    have htu : t ≤ u := hf_mono.le_iff_le.mp hfts
    rw [hconj u] at hgs
    have hgu : g₁ u ≤ lo := hφ_mono.le_iff_le.mp hgs
    exact hf_mono.monotone (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨htu, hgu⟩)

lemma hitAbove_conj {g₁ g₂ : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0} {φ : ℝ → ℝ}
    (hg₁ : GoodPath g₁) (hf_cont : Continuous f) (hf_mono : StrictMono f)
    (hf_top : Tendsto f atTop atTop) (hφ_mono : StrictMono φ)
    (hconj : ∀ t, g₂ (f t) = φ (g₁ t)) (t : ℝ≥0) (hi : ℝ) :
    hitAbove g₂ (f t) (φ hi) = f (hitAbove g₁ t hi) := by
  have hne₁ : {s : ℝ≥0 | t ≤ s ∧ hi ≤ g₁ s}.Nonempty := by
    obtain ⟨s, hts, hs⟩ := goodPath_unbdd_above_after hg₁ t hi
    exact ⟨s, hts, le_of_lt hs⟩
  have hspec₁ := hitAbove_spec hg₁.cont t hi hne₁
  have hmem₂ : f (hitAbove g₁ t hi) ∈ {s : ℝ≥0 | f t ≤ s ∧ φ hi ≤ g₂ s} := by
    refine ⟨hf_mono.monotone hspec₁.1, ?_⟩
    rw [hconj]; exact hφ_mono.monotone hspec₁.2.1
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ _ => zero_le⟩ hmem₂
  · refine le_csInf ⟨f (hitAbove g₁ t hi), hmem₂⟩ ?_
    rintro s ⟨hfts, hgs⟩
    have hs_range : s ∈ range f := by
      obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hf_top s)
      obtain ⟨u, _, hfu⟩ := intermediate_value_Icc (zero_le) hf_cont.continuousOn
        ⟨le_trans (hf_mono.monotone (zero_le)) hfts, hT T le_rfl⟩
      exact ⟨u, hfu⟩
    obtain ⟨u, rfl⟩ := hs_range
    have htu : t ≤ u := hf_mono.le_iff_le.mp hfts
    rw [hconj u] at hgs
    have hgu : hi ≤ g₁ u := hφ_mono.le_iff_le.mp hgs
    exact hf_mono.monotone (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨htu, hgu⟩)

lemma hitExit_conj {g₁ g₂ : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0} {φ : ℝ → ℝ}
    (hg₁ : GoodPath g₁) (hf_cont : Continuous f) (hf_mono : StrictMono f)
    (hf_top : Tendsto f atTop atTop) (hφ_mono : StrictMono φ)
    (hconj : ∀ t, g₂ (f t) = φ (g₁ t)) (t : ℝ≥0) (lo hi : ℝ) :
    hitExit g₂ (f t) (φ lo) (φ hi) = f (hitExit g₁ t lo hi) := by
  have hne₁ : {s : ℝ≥0 | t ≤ s ∧ (g₁ s ≤ lo ∨ hi ≤ g₁ s)}.Nonempty := by
    obtain ⟨s, hts, hs⟩ := goodPath_unbdd_above_after hg₁ t hi
    exact ⟨s, hts, Or.inr (le_of_lt hs)⟩
  have hspec₁ := hitExit_spec hg₁.cont t lo hi hne₁
  have hmem₂ : f (hitExit g₁ t lo hi) ∈ {s : ℝ≥0 | f t ≤ s ∧ (g₂ s ≤ φ lo ∨ φ hi ≤ g₂ s)} := by
    refine ⟨hf_mono.monotone hspec₁.1, ?_⟩
    rw [hconj]
    exact hspec₁.2.1.imp (fun h => hφ_mono.monotone h) (fun h => hφ_mono.monotone h)
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ _ => zero_le⟩ hmem₂
  · refine le_csInf ⟨f (hitExit g₁ t lo hi), hmem₂⟩ ?_
    rintro s ⟨hfts, hgs⟩
    have hs_range : s ∈ range f := by
      obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hf_top s)
      obtain ⟨u, _, hfu⟩ := intermediate_value_Icc (zero_le) hf_cont.continuousOn
        ⟨le_trans (hf_mono.monotone (zero_le)) hfts, hT T le_rfl⟩
      exact ⟨u, hfu⟩
    obtain ⟨u, rfl⟩ := hs_range
    have htu : t ≤ u := hf_mono.le_iff_le.mp hfts
    rw [hconj u] at hgs
    have hgu : g₁ u ≤ lo ∨ hi ≤ g₁ u :=
      hgs.imp (fun h => hφ_mono.le_iff_le.mp h) (fun h => hφ_mono.le_iff_le.mp h)
    exact hf_mono.monotone (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨htu, hgu⟩)

lemma sSup_Icc_conj {g₁ g₂ : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0} {φ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hf_cont : Continuous f) (hf_mono : StrictMono f)
    (hφ_mono : StrictMono φ) (hconj : ∀ t, g₂ (f t) = φ (g₁ t))
    {a b : ℝ≥0} (hab : a ≤ b) :
    sSup (g₂ '' Icc (f a) (f b)) = φ (sSup (g₁ '' Icc a b)) := by
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨tmax, htmax_mem, htmax⟩ := isCompact_Icc.exists_isMaxOn hne hg₁.continuousOn
  have hsup1 : sSup (g₁ '' Icc a b) = g₁ tmax :=
    le_antisymm (csSup_le (hne.image g₁) (by rintro _ ⟨t, ht, rfl⟩; exact htmax ht))
      (le_csSup (isCompact_Icc.image hg₁).bddAbove ⟨tmax, htmax_mem, rfl⟩)
  rw [hsup1]
  have himg : f '' Icc a b = Icc (f a) (f b) := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨hf_mono.monotone ht.1, hf_mono.monotone ht.2⟩
    · intro hs; exact intermediate_value_Icc hab hf_cont.continuousOn hs
  rw [← himg, ← image_comp]
  have hcomp_eq : g₂ ∘ f = φ ∘ g₁ := by ext t; exact hconj t
  rw [hcomp_eq]
  have hbdd : BddAbove ((φ ∘ g₁) '' Icc a b) := ⟨φ (g₁ tmax), by
    rintro _ ⟨t, ht, rfl⟩; exact hφ_mono.monotone (htmax ht)⟩
  apply le_antisymm
  · refine csSup_le (hne.image (φ ∘ g₁)) ?_
    rintro _ ⟨t, ht, rfl⟩; exact hφ_mono.monotone (htmax ht)
  · exact le_csSup hbdd ⟨tmax, htmax_mem, rfl⟩

lemma sInf_Icc_conj {g₁ g₂ : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0} {φ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hf_cont : Continuous f) (hf_mono : StrictMono f)
    (hφ_mono : StrictMono φ) (hconj : ∀ t, g₂ (f t) = φ (g₁ t))
    {a b : ℝ≥0} (hab : a ≤ b) :
    sInf (g₂ '' Icc (f a) (f b)) = φ (sInf (g₁ '' Icc a b)) := by
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨tmin, htmin_mem, htmin⟩ := isCompact_Icc.exists_isMinOn hne hg₁.continuousOn
  have hinf1 : sInf (g₁ '' Icc a b) = g₁ tmin :=
    le_antisymm (csInf_le (isCompact_Icc.image hg₁).bddBelow ⟨tmin, htmin_mem, rfl⟩)
      (le_csInf (hne.image g₁) (by rintro _ ⟨t, ht, rfl⟩; exact htmin ht))
  rw [hinf1]
  have himg : f '' Icc a b = Icc (f a) (f b) := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨hf_mono.monotone ht.1, hf_mono.monotone ht.2⟩
    · intro hs; exact intermediate_value_Icc hab hf_cont.continuousOn hs
  rw [← himg, ← image_comp]
  have hcomp_eq : g₂ ∘ f = φ ∘ g₁ := by ext t; exact hconj t
  rw [hcomp_eq]
  have hbdd : BddBelow ((φ ∘ g₁) '' Icc a b) := ⟨φ (g₁ tmin), by
    rintro _ ⟨t, ht, rfl⟩; exact hφ_mono.monotone (htmin ht)⟩
  apply le_antisymm
  · exact csInf_le hbdd ⟨tmin, htmin_mem, rfl⟩
  · refine le_csInf (hne.image (φ ∘ g₁)) ?_
    rintro _ ⟨t, ht, rfl⟩; exact hφ_mono.monotone (htmin ht)

/-- State of the canonical order-invariant excursion recursion. -/
structure RecState where
  b : ℝ≥0
  m : ℝ
  M : ℝ
  τ : ℝ≥0
  bit : Bool

noncomputable def initState (g : ℝ≥0 → ℝ) (a₀ b₀ : ℝ≥0) : RecState :=
  let m₀ := sInf (g '' Icc a₀ b₀)
  let M₀ := sSup (g '' Icc a₀ b₀)
  let τ₀ := hitExit g b₀ m₀ M₀
  ⟨b₀, m₀, M₀, τ₀, decide (M₀ ≤ g τ₀)⟩

noncomputable def nextState (g : ℝ≥0 → ℝ) (st : RecState) : RecState :=
  if st.bit then
    let σ := hitBelow g st.τ st.m
    let M' := sSup (g '' Icc st.τ σ)
    let b' := hitAbove g σ st.M
    let m' := sInf (g '' Icc σ b')
    let τ' := hitExit g b' m' M'
    ⟨b', m', M', τ', decide (M' ≤ g τ')⟩
  else
    let σ := hitAbove g st.τ st.M
    let m' := sInf (g '' Icc st.τ σ)
    let b' := hitBelow g σ st.m
    let M' := sSup (g '' Icc σ b')
    let τ' := hitExit g b' m' M'
    ⟨b', m', M', τ', decide (M' ≤ g τ')⟩

noncomputable def recSeq (g : ℝ≥0 → ℝ) (a₀ b₀ : ℝ≥0) : ℕ → RecState
  | 0 => initState g a₀ b₀
  | k + 1 => nextState g (recSeq g a₀ b₀ k)

/-- Invariants of `recSeq` along any `GoodPath g` with `a₀ < b₀`. -/
lemma recSeq_invariants {g : ℝ≥0 → ℝ} (hg : GoodPath g) {a₀ b₀ : ℝ≥0} (hab : a₀ < b₀) :
    ∀ k : ℕ,
      let st := recSeq g a₀ b₀ k
      b₀ ≤ st.b ∧ st.b ≤ st.τ ∧
      st.m < st.M ∧
      st.m ≤ sInf (g '' Icc a₀ b₀) ∧ sSup (g '' Icc a₀ b₀) ≤ st.M ∧
      (st.bit = true → st.M ≤ g st.τ) ∧ (st.bit = false → g st.τ ≤ st.m) := by
  have hmM0 : sInf (g '' Icc a₀ b₀) < sSup (g '' Icc a₀ b₀) := by
    obtain ⟨tmin, htmin_mem, htmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨a₀, le_rfl, le_of_lt hab⟩ hg.cont.continuousOn
    obtain ⟨tmax, htmax_mem, htmax⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a₀, le_rfl, le_of_lt hab⟩ hg.cont.continuousOn
    have hinf : sInf (g '' Icc a₀ b₀) = g tmin :=
      le_antisymm (csInf_le (isCompact_Icc.image hg.cont).bddBelow ⟨tmin, htmin_mem, rfl⟩)
        (le_csInf ⟨g a₀, a₀, ⟨le_rfl, le_of_lt hab⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact htmin ht))
    have hsup : sSup (g '' Icc a₀ b₀) = g tmax :=
      le_antisymm (csSup_le ⟨g a₀, a₀, ⟨le_rfl, le_of_lt hab⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact htmax ht))
        (le_csSup (isCompact_Icc.image hg.cont).bddAbove ⟨tmax, htmax_mem, rfl⟩)
    rw [hinf, hsup]
    rcases eq_or_lt_of_le (show g tmin ≤ g tmax from htmax htmin_mem) with heq | hlt
    · exfalso
      apply hg.noFlat a₀ b₀ hab
      intro t ht
      have h1 : g tmin ≤ g t := htmin ht
      have h2 : g t ≤ g tmax := htmax ht
      have h3 : g tmin ≤ g a₀ := htmin ⟨le_rfl, le_of_lt hab⟩
      have h4 : g a₀ ≤ g tmax := htmax ⟨le_rfl, le_of_lt hab⟩
      linarith
    · exact hlt
  intro k
  induction k with
  | zero =>
    dsimp [recSeq, initState]
    have hne : {s : ℝ≥0 | b₀ ≤ s ∧ (g s ≤ sInf (g '' Icc a₀ b₀) ∨ sSup (g '' Icc a₀ b₀) ≤ g s)}.Nonempty := by
      obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg b₀ (sSup (g '' Icc a₀ b₀))
      exact ⟨s, hs1, Or.inr (le_of_lt hs2)⟩
    have hsp := hitExit_spec hg.cont b₀ (sInf (g '' Icc a₀ b₀)) (sSup (g '' Icc a₀ b₀)) hne
    refine ⟨le_rfl, hsp.1, hmM0, le_rfl, le_rfl, ?_, ?_⟩
    · intro h; exact of_decide_eq_true h
    · intro h
      have hnot : ¬ sSup (g '' Icc a₀ b₀) ≤ g (hitExit g b₀ (sInf (g '' Icc a₀ b₀)) (sSup (g '' Icc a₀ b₀))) :=
        of_decide_eq_false h
      exact hsp.2.1.resolve_right hnot
  | succ k ih =>
    rcases ih with ⟨hb0, hbτ, hmM, hm0, hM0, hbt, hbf⟩
    dsimp [recSeq, nextState]
    by_cases hbit : (recSeq g a₀ b₀ k).bit = true
    · simp only [hbit, ↓reduceIte]
      set st := recSeq g a₀ b₀ k
      have hσ_ne : {s : ℝ≥0 | st.τ ≤ s ∧ g s ≤ st.m}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg st.τ st.m
        exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ := hitBelow_spec hg.cont st.τ st.m hσ_ne
      set σ := hitBelow g st.τ st.m
      have hM'_ge : st.M ≤ sSup (g '' Icc st.τ σ) :=
        le_trans (hbt hbit) (le_csSup (isCompact_Icc.image hg.cont).bddAbove ⟨st.τ, ⟨le_rfl, hσ.1⟩, rfl⟩)
      have hb'_ne : {s : ℝ≥0 | σ ≤ s ∧ st.M ≤ g s}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg σ st.M
        exact ⟨s, hs1, le_of_lt hs2⟩
      have hb' := hitAbove_spec hg.cont σ st.M hb'_ne
      set b' := hitAbove g σ st.M
      have hm'_le : sInf (g '' Icc σ b') ≤ st.m :=
        le_trans (csInf_le (isCompact_Icc.image hg.cont).bddBelow ⟨σ, ⟨le_rfl, hb'.1⟩, rfl⟩) hσ.2.1
      set m' := sInf (g '' Icc σ b')
      set M' := sSup (g '' Icc st.τ σ)
      have hτ'_ne : {s : ℝ≥0 | b' ≤ s ∧ (g s ≤ m' ∨ M' ≤ g s)}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg b' M'
        exact ⟨s, hs1, Or.inr (le_of_lt hs2)⟩
      have hτ' := hitExit_spec hg.cont b' m' M' hτ'_ne
      refine ⟨le_trans hb0 (le_trans hbτ (le_trans hσ.1 hb'.1)), hτ'.1,
        lt_of_le_of_lt hm'_le (lt_of_lt_of_le hmM hM'_ge),
        le_trans hm'_le hm0, le_trans hM0 hM'_ge, ?_, ?_⟩
      · intro h; exact of_decide_eq_true h
      · intro h; exact hτ'.2.1.resolve_right (of_decide_eq_false h)
    · have hbitf : (recSeq g a₀ b₀ k).bit = false := Bool.eq_false_iff.mpr hbit
      simp only [hbitf, Bool.false_eq_true, ↓reduceIte]
      set st := recSeq g a₀ b₀ k
      have hσ_ne : {s : ℝ≥0 | st.τ ≤ s ∧ st.M ≤ g s}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg st.τ st.M
        exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ := hitAbove_spec hg.cont st.τ st.M hσ_ne
      set σ := hitAbove g st.τ st.M
      have hm'_le : sInf (g '' Icc st.τ σ) ≤ st.m :=
        le_trans (csInf_le (isCompact_Icc.image hg.cont).bddBelow ⟨st.τ, ⟨le_rfl, hσ.1⟩, rfl⟩) (hbf hbitf)
      have hb'_ne : {s : ℝ≥0 | σ ≤ s ∧ g s ≤ st.m}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg σ st.m
        exact ⟨s, hs1, le_of_lt hs2⟩
      have hb' := hitBelow_spec hg.cont σ st.m hb'_ne
      set b' := hitBelow g σ st.m
      have hM'_ge : st.M ≤ sSup (g '' Icc σ b') :=
        le_trans hσ.2.1 (le_csSup (isCompact_Icc.image hg.cont).bddAbove ⟨σ, ⟨le_rfl, hb'.1⟩, rfl⟩)
      set m' := sInf (g '' Icc st.τ σ)
      set M' := sSup (g '' Icc σ b')
      have hτ'_ne : {s : ℝ≥0 | b' ≤ s ∧ (g s ≤ m' ∨ M' ≤ g s)}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg b' M'
        exact ⟨s, hs1, Or.inr (le_of_lt hs2)⟩
      have hτ' := hitExit_spec hg.cont b' m' M' hτ'_ne
      refine ⟨le_trans hb0 (le_trans hbτ (le_trans hσ.1 hb'.1)), hτ'.1,
        lt_of_le_of_lt hm'_le (lt_of_lt_of_le hmM hM'_ge),
        le_trans hm'_le hm0, le_trans hM0 hM'_ge, ?_, ?_⟩
      · intro h; exact of_decide_eq_true h
      · intro h; exact hτ'.2.1.resolve_right (of_decide_eq_false h)

/-- Order-invariance of the entire recursion `recSeq` under `(f, φ)`. -/
lemma recSeq_conj {g₁ g₂ : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0} {φ : ℝ → ℝ}
    (hg₁ : GoodPath g₁) (hf_cont : Continuous f) (hf_mono : StrictMono f)
    (hf_top : Tendsto f atTop atTop) (hφ_mono : StrictMono φ)
    (hconj : ∀ t, g₂ (f t) = φ (g₁ t)) {a₀ b₀ : ℝ≥0} (hab : a₀ < b₀) :
    ∀ k : ℕ,
      let s₁ := recSeq g₁ a₀ b₀ k
      let s₂ := recSeq g₂ (f a₀) (f b₀) k
      s₂.b = f s₁.b ∧ s₂.m = φ s₁.m ∧ s₂.M = φ s₁.M ∧ s₂.τ = f s₁.τ ∧ s₂.bit = s₁.bit := by
  intro k
  induction k with
  | zero =>
    dsimp [recSeq, initState]
    have hm := sInf_Icc_conj hg₁.cont hf_cont hf_mono hφ_mono hconj (le_of_lt hab)
    have hM := sSup_Icc_conj hg₁.cont hf_cont hf_mono hφ_mono hconj (le_of_lt hab)
    have hτ := hitExit_conj hg₁ hf_cont hf_mono hf_top hφ_mono hconj b₀
      (sInf (g₁ '' Icc a₀ b₀)) (sSup (g₁ '' Icc a₀ b₀))
    refine ⟨rfl, hm, hM, ?_, ?_⟩
    · rw [hm, hM, hτ]
    · rw [hm, hM, hτ, hconj]
      exact decide_eq_decide.mpr hφ_mono.le_iff_le
  | succ k ih =>
    rcases ih with ⟨hb, hm, hM, hτ, hbit⟩
    set s₁ := recSeq g₁ a₀ b₀ k
    set s₂ := recSeq g₂ (f a₀) (f b₀) k
    have hinv := recSeq_invariants hg₁ hab k
    show (nextState g₂ s₂).b = f (nextState g₁ s₁).b ∧
      (nextState g₂ s₂).m = φ (nextState g₁ s₁).m ∧
      (nextState g₂ s₂).M = φ (nextState g₁ s₁).M ∧
      (nextState g₂ s₂).τ = f (nextState g₁ s₁).τ ∧
      (nextState g₂ s₂).bit = (nextState g₁ s₁).bit
    dsimp [nextState]
    rw [hbit]
    by_cases hbt : s₁.bit = true
    · simp only [hbt, ↓reduceIte]
      have hσ_ne : {s : ℝ≥0 | s₁.τ ≤ s ∧ g₁ s ≤ s₁.m}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg₁ s₁.τ s₁.m
        exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ_le : s₁.τ ≤ hitBelow g₁ s₁.τ s₁.m := (hitBelow_spec hg₁.cont s₁.τ s₁.m hσ_ne).1
      have hσ := hitBelow_conj hg₁ hf_cont hf_mono hf_top hφ_mono hconj s₁.τ s₁.m
      rw [← hτ, ← hm] at hσ
      have hM' := sSup_Icc_conj hg₁.cont hf_cont hf_mono hφ_mono hconj hσ_le
      rw [← hτ, ← hσ] at hM'
      have hb'_ne : {s : ℝ≥0 | hitBelow g₁ s₁.τ s₁.m ≤ s ∧ s₁.M ≤ g₁ s}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg₁ _ s₁.M
        exact ⟨s, hs1, le_of_lt hs2⟩
      have hb'_le : hitBelow g₁ s₁.τ s₁.m ≤ hitAbove g₁ (hitBelow g₁ s₁.τ s₁.m) s₁.M :=
        (hitAbove_spec hg₁.cont _ s₁.M hb'_ne).1
      have hb' := hitAbove_conj hg₁ hf_cont hf_mono hf_top hφ_mono hconj (hitBelow g₁ s₁.τ s₁.m) s₁.M
      rw [← hσ, ← hM] at hb'
      have hm' := sInf_Icc_conj hg₁.cont hf_cont hf_mono hφ_mono hconj hb'_le
      rw [← hσ, ← hb'] at hm'
      have hτ' := hitExit_conj hg₁ hf_cont hf_mono hf_top hφ_mono hconj
        (hitAbove g₁ (hitBelow g₁ s₁.τ s₁.m) s₁.M)
        (sInf (g₁ '' Icc (hitBelow g₁ s₁.τ s₁.m) (hitAbove g₁ (hitBelow g₁ s₁.τ s₁.m) s₁.M)))
        (sSup (g₁ '' Icc s₁.τ (hitBelow g₁ s₁.τ s₁.m)))
      rw [← hb', ← hm', ← hM'] at hτ'
      refine ⟨hb', hm', hM', hτ', ?_⟩
      rw [hτ', hM', hconj]
      exact decide_eq_decide.mpr hφ_mono.le_iff_le
    · have hbf : s₁.bit = false := Bool.eq_false_iff.mpr hbt
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hσ_ne : {s : ℝ≥0 | s₁.τ ≤ s ∧ s₁.M ≤ g₁ s}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg₁ s₁.τ s₁.M
        exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ_le : s₁.τ ≤ hitAbove g₁ s₁.τ s₁.M := (hitAbove_spec hg₁.cont s₁.τ s₁.M hσ_ne).1
      have hσ := hitAbove_conj hg₁ hf_cont hf_mono hf_top hφ_mono hconj s₁.τ s₁.M
      rw [← hτ, ← hM] at hσ
      have hm' := sInf_Icc_conj hg₁.cont hf_cont hf_mono hφ_mono hconj hσ_le
      rw [← hτ, ← hσ] at hm'
      have hb'_ne : {s : ℝ≥0 | hitAbove g₁ s₁.τ s₁.M ≤ s ∧ g₁ s ≤ s₁.m}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg₁ _ s₁.m
        exact ⟨s, hs1, le_of_lt hs2⟩
      have hb'_le : hitAbove g₁ s₁.τ s₁.M ≤ hitBelow g₁ (hitAbove g₁ s₁.τ s₁.M) s₁.m :=
        (hitBelow_spec hg₁.cont _ s₁.m hb'_ne).1
      have hb' := hitBelow_conj hg₁ hf_cont hf_mono hf_top hφ_mono hconj (hitAbove g₁ s₁.τ s₁.M) s₁.m
      rw [← hσ, ← hm] at hb'
      have hM' := sSup_Icc_conj hg₁.cont hf_cont hf_mono hφ_mono hconj hb'_le
      rw [← hσ, ← hb'] at hM'
      have hτ' := hitExit_conj hg₁ hf_cont hf_mono hf_top hφ_mono hconj
        (hitBelow g₁ (hitAbove g₁ s₁.τ s₁.M) s₁.m)
        (sInf (g₁ '' Icc s₁.τ (hitAbove g₁ s₁.τ s₁.M)))
        (sSup (g₁ '' Icc (hitAbove g₁ s₁.τ s₁.M) (hitBelow g₁ (hitAbove g₁ s₁.τ s₁.M) s₁.m)))
      rw [← hb', ← hm', ← hM'] at hτ'
      refine ⟨hb', hm', hM', hτ', ?_⟩
      rw [hτ', hM', hconj]
      exact decide_eq_decide.mpr hφ_mono.le_iff_le

/-- Along any `GoodPath g`, the exit times `(recSeq g a₀ b₀ k).τ` escape past any finite time `T`. -/
lemma recSeq_tau_escapes {g : ℝ≥0 → ℝ} (hg : GoodPath g) {a₀ b₀ : ℝ≥0} (hab : a₀ < b₀) (T : ℝ≥0) :
    ∃ K : ℕ, T ≤ (recSeq g a₀ b₀ K).τ := by
  by_contra hlt
  push Not at hlt
  have hmono : Monotone (fun k => (recSeq g a₀ b₀ k).τ) := by
    refine monotone_nat_of_le_succ fun k => ?_
    have hinv := recSeq_invariants hg hab k
    have hinv1 := recSeq_invariants hg hab (k + 1)
    have hτ_le_b' : (recSeq g a₀ b₀ k).τ ≤ (recSeq g a₀ b₀ (k + 1)).b := by
      dsimp [recSeq, nextState]
      by_cases hbit : (recSeq g a₀ b₀ k).bit = true
      · simp only [hbit, ↓reduceIte]
        have hσ_ne : {s : ℝ≥0 | (recSeq g a₀ b₀ k).τ ≤ s ∧ g s ≤ (recSeq g a₀ b₀ k).m}.Nonempty := by
          obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
        have hb'_ne : {s : ℝ≥0 | hitBelow g (recSeq g a₀ b₀ k).τ (recSeq g a₀ b₀ k).m ≤ s ∧
            (recSeq g a₀ b₀ k).M ≤ g s}.Nonempty := by
          obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
        exact le_trans (hitBelow_spec hg.cont _ _ hσ_ne).1 (hitAbove_spec hg.cont _ _ hb'_ne).1
      · have hbf : (recSeq g a₀ b₀ k).bit = false := Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hσ_ne : {s : ℝ≥0 | (recSeq g a₀ b₀ k).τ ≤ s ∧ (recSeq g a₀ b₀ k).M ≤ g s}.Nonempty := by
          obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
        have hb'_ne : {s : ℝ≥0 | hitAbove g (recSeq g a₀ b₀ k).τ (recSeq g a₀ b₀ k).M ≤ s ∧
            g s ≤ (recSeq g a₀ b₀ k).m}.Nonempty := by
          obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
        exact le_trans (hitAbove_spec hg.cont _ _ hσ_ne).1 (hitBelow_spec hg.cont _ _ hb'_ne).1
    exact le_trans hτ_le_b' hinv1.2.1
  have hbdd : BddAbove (range fun k => (recSeq g a₀ b₀ k).τ) :=
    ⟨T, by rintro _ ⟨k, rfl⟩; exact le_of_lt (hlt k)⟩
  let L : ℝ≥0 := sSup (range fun k => (recSeq g a₀ b₀ k).τ)
  have hL_tend : Tendsto (fun k => (recSeq g a₀ b₀ k).τ) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono hbdd
  have hinv0 := recSeq_invariants hg hab 0
  let gap : ℝ := sSup (g '' Icc a₀ b₀) - sInf (g '' Icc a₀ b₀)
  have hgap : 0 < gap := sub_pos.mpr hinv0.2.2.1
  -- At every step k, there is a time σ_k ∈ [τ_k, τ_{k+1}] with |g σ_k - g τ_k| ≥ gap!
  have hosc : ∀ k : ℕ, ∃ σ : ℝ≥0, (recSeq g a₀ b₀ k).τ ≤ σ ∧ σ ≤ (recSeq g a₀ b₀ (k + 1)).τ ∧
      gap ≤ |g σ - g (recSeq g a₀ b₀ k).τ| := by
    intro k
    have hinv := recSeq_invariants hg hab k
    have hinv1 := recSeq_invariants hg hab (k + 1)
    by_cases hbit : (recSeq g a₀ b₀ k).bit = true
    · set st := recSeq g a₀ b₀ k
      have hσ_ne : {s : ℝ≥0 | st.τ ≤ s ∧ g s ≤ st.m}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ := hitBelow_spec hg.cont st.τ st.m hσ_ne
      set σ := hitBelow g st.τ st.m
      have hb'_ne : {s : ℝ≥0 | σ ≤ s ∧ st.M ≤ g s}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ_le : σ ≤ (recSeq g a₀ b₀ (k + 1)).τ := by
        have h1 : σ ≤ (recSeq g a₀ b₀ (k + 1)).b := by
          change σ ≤ (nextState g st).b
          dsimp [nextState]; simp only [hbit, ↓reduceIte]
          exact (hitAbove_spec hg.cont σ st.M hb'_ne).1
        exact le_trans h1 hinv1.2.1
      refine ⟨σ, hσ.1, hσ_le, ?_⟩
      have h1 : g σ ≤ sInf (g '' Icc a₀ b₀) := le_trans hσ.2.1 hinv.2.2.2.1
      have h2 : sSup (g '' Icc a₀ b₀) ≤ g st.τ := le_trans hinv.2.2.2.2.1 (hinv.2.2.2.2.2.1 hbit)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hbf : (recSeq g a₀ b₀ k).bit = false := Bool.eq_false_iff.mpr hbit
      set st := recSeq g a₀ b₀ k
      have hσ_ne : {s : ℝ≥0 | st.τ ≤ s ∧ st.M ≤ g s}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ := hitAbove_spec hg.cont st.τ st.M hσ_ne
      set σ := hitAbove g st.τ st.M
      have hb'_ne : {s : ℝ≥0 | σ ≤ s ∧ g s ≤ st.m}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ_le : σ ≤ (recSeq g a₀ b₀ (k + 1)).τ := by
        have h1 : σ ≤ (recSeq g a₀ b₀ (k + 1)).b := by
          change σ ≤ (nextState g st).b
          dsimp [nextState]; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          exact (hitBelow_spec hg.cont σ st.m hb'_ne).1
        exact le_trans h1 hinv1.2.1
      refine ⟨σ, hσ.1, hσ_le, ?_⟩
      have h1 : sSup (g '' Icc a₀ b₀) ≤ g σ := le_trans hinv.2.2.2.2.1 hσ.2.1
      have h2 : g st.τ ≤ sInf (g '' Icc a₀ b₀) := le_trans (hinv.2.2.2.2.2.2 hbf) hinv.2.2.2.1
      rw [abs_of_nonneg (by linarith)]
      linarith
  obtain ⟨δ, hδ, hcont_L⟩ := Metric.continuousAt_iff.mp hg.cont.continuousAt (gap / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL_tend δ hδ
  obtain ⟨σ, hσ1, hσ2, hgap_le⟩ := hosc N
  have hτN_le : (recSeq g a₀ b₀ N).τ ≤ L := le_csSup hbdd ⟨N, rfl⟩
  have hσ_le_L : σ ≤ L := le_trans hσ2 (le_csSup hbdd ⟨N + 1, rfl⟩)
  have hd_τ : dist (recSeq g a₀ b₀ N).τ L < δ := hN N le_rfl
  have hd_σ : dist σ L < δ := by
    rw [NNReal.dist_eq, abs_of_nonpos (by linarith [NNReal.coe_le_coe.mpr hσ_le_L])]
    rw [NNReal.dist_eq, abs_of_nonpos (by linarith [NNReal.coe_le_coe.mpr hτN_le])] at hd_τ
    linarith [NNReal.coe_le_coe.mpr hσ1]
  have h1 : |g (recSeq g a₀ b₀ N).τ - g L| < gap / 3 := by simpa [Real.dist_eq] using hcont_L hd_τ
  have h2 : |g σ - g L| < gap / 3 := by simpa [Real.dist_eq] using hcont_L hd_σ
  have htri : |g σ - g (recSeq g a₀ b₀ N).τ| ≤ |g σ - g L| + |g (recSeq g a₀ b₀ N).τ - g L| := by
    have : g σ - g (recSeq g a₀ b₀ N).τ = (g σ - g L) - (g (recSeq g a₀ b₀ N).τ - g L) := by ring
    rw [this]; exact abs_sub _ _
  linarith

/-! ### Explicit piecewise-linear tubes forcing `nextState.bit = false` or `true` -/

/-- Slopes of `γ₀`: `0 → +3 → -1.2 → +0.2 → -2.0` on `[0, 1, 2, 3, 4]`. -/
def slopesFalse : Fin 4 → ℝ := ![3, -4.2, 1.4, -2.2]

/-- Slopes of `γ₁`: `0 → +0.5 → -3.0 → +1.0 → +1.0` on `[0, 1, 2, 3, 4]`. -/
def slopesTrue : Fin 4 → ℝ := ![0.5, -3.5, 4, 0]

/-- Negated slopes for the `st.bit = false` branch. -/
def negSlopes (s : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => -s i

lemma pwLinear4_neg (slopes : Fin 4 → ℝ) (t : ℝ) :
    pwLinear4 (negSlopes slopes) t = -pwLinear4 slopes t := by
  unfold pwLinear4 negSlopes
  split_ifs <;> ring

/-- If `st.bit = true` (`g st.τ ≥ st.M`, `H = st.M - st.m > 0`) and the rescaled shifted path
`B(s) = H⁻¹ (g(st.τ + H² s) - g(st.τ))` lies within `0.1` of `γ₀` on `[0, 4]`,
and `g st.τ = st.M`, then `(nextState g st).bit = false`! -/
lemma tube_forces_bit_false_of_true {g : ℝ≥0 → ℝ} (hg : Continuous g) (st : RecState)
    (hbit : st.bit = true) (hgt : g st.τ = st.M) (hmM : st.m < st.M)
    (htube : ∀ s : ℝ≥0, s ≤ 4 →
      |(st.M - st.m)⁻¹ * (g (st.τ + ⟨(st.M - st.m) ^ 2, sq_nonneg _⟩ * s) - g st.τ) -
        pwLinear4 slopesFalse (s : ℝ)| < 0.1) :
    (nextState g st).bit = false := by
  set H : ℝ := st.M - st.m
  have hH : 0 < H := sub_pos.mpr hmM
  let H2 : ℝ≥0 := ⟨H ^ 2, sq_nonneg H⟩
  have hH2_pos : 0 < H2 := by change (0 : ℝ) < H ^ 2; positivity
  have hB : ∀ s : ℝ≥0, s ≤ 4 →
      |g (st.τ + H2 * s) - (st.M + H * pwLinear4 slopesFalse (s : ℝ))| < 0.1 * H := by
    intro s hs
    have h1 := htube s hs
    have h2 : H * |(st.M - st.m)⁻¹ * (g (st.τ + H2 * s) - g st.τ) - pwLinear4 slopesFalse (s : ℝ)| <
        H * 0.1 := mul_lt_mul_of_pos_left h1 hH
    rw [← abs_of_pos hH, ← abs_mul] at h2
    have heq : H * ((st.M - st.m)⁻¹ * (g (st.τ + H2 * s) - g st.τ) - pwLinear4 slopesFalse (s : ℝ)) =
        g (st.τ + H2 * s) - (st.M + H * pwLinear4 slopesFalse (s : ℝ)) := by
      have hH0 : H ≠ 0 := ne_of_gt hH
      rw [hgt]; field_simp [H, hH0]; ring
    rw [heq, abs_of_pos hH] at h2; linarith
  -- Evaluate pwLinear4 slopesFalse at key points and intervals
  have hp01 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → pwLinear4 slopesFalse s = 3 * s := fun s _ hs => by
    simp [pwLinear4, slopesFalse, hs]
  have hp12 : ∀ s : ℝ, 1 ≤ s → s ≤ 2 → pwLinear4 slopesFalse s = 3 - 4.2 * (s - 1) := fun s hs1 hs2 => by
    unfold pwLinear4 slopesFalse
    by_cases h : s ≤ 1
    · have : s = 1 := le_antisymm h hs1; subst this; norm_num
    · simp only [h, hs2, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hp23 : ∀ s : ℝ, 2 ≤ s → s ≤ 3 → pwLinear4 slopesFalse s = -1.2 + 1.4 * (s - 2) := fun s hs2 hs3 => by
    unfold pwLinear4 slopesFalse
    have h1 : ¬ s ≤ 1 := by linarith
    by_cases h2 : s ≤ 2
    · have : s = 2 := le_antisymm h2 hs2; subst this; norm_num
    · simp only [h1, h2, hs3, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hp34 : ∀ s : ℝ, 3 ≤ s → s ≤ 4 → pwLinear4 slopesFalse s = 0.2 - 2.2 * (s - 3) := fun s hs3 hs4 => by
    unfold pwLinear4 slopesFalse
    have h1 : ¬ s ≤ 1 := by linarith
    have h2 : ¬ s ≤ 2 := by linarith
    by_cases h3 : s ≤ 3
    · have : s = 3 := le_antisymm h3 hs3; subst this; simp [Fin.isValue]; norm_num
    · simp only [h1, h2, h3, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring
  have hval : ∀ t : ℝ≥0, st.τ ≤ t → t ≤ st.τ + H2 * 4 →
      ∃ s : ℝ≥0, s ≤ 4 ∧ t = st.τ + H2 * s := by
    intro t ht1 ht2
    refine ⟨(t - st.τ) / H2, ?_, ?_⟩
    · rw [div_le_iff₀ hH2_pos]
      have : t - st.τ ≤ H2 * 4 := tsub_le_iff_left.mpr ht2
      rwa [mul_comm]
    · rw [mul_div_cancel₀ _ (ne_of_gt hH2_pos), add_tsub_cancel_of_le ht1]
  -- 1. Show σ ∈ (st.τ + H2*1, st.τ + H2*2]
  have hg2_lt : g (st.τ + H2 * 2) < st.m := by
    have h := (abs_lt.mp (hB 2 (by norm_num))).2
    push_cast at h
    rw [hp12 2 (by norm_num) (by norm_num)] at h
    dsimp [H] at h; linarith
  have hσ_ne : {s : ℝ≥0 | st.τ ≤ s ∧ g s ≤ st.m}.Nonempty :=
    ⟨st.τ + H2 * 2, le_add_right le_rfl, le_of_lt hg2_lt⟩
  set σ := hitBelow g st.τ st.m
  have hσ_spec := hitBelow_spec hg st.τ st.m hσ_ne
  have hσ_le2 : σ ≤ st.τ + H2 * 2 := csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨le_add_right le_rfl, le_of_lt hg2_lt⟩
  have hσ_gt1 : st.τ + H2 * 1 < σ := by
    by_contra hle
    obtain ⟨s, hs4, hs_eq⟩ := hval σ hσ_spec.1 (le_trans hσ_le2 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    have hs1 : (s : ℝ) ≤ 1 := by
      have := NNReal.coe_le_coe.mpr (not_lt.mp hle)
      rw [hs_eq] at this; push_cast at this
      have hH2_r : (0 : ℝ) < (H2 : ℝ) := hH2_pos
      nlinarith
    have h := (abs_lt.mp (hB s hs4)).1
    rw [← hs_eq, hp01 (s : ℝ) (NNReal.coe_nonneg s) hs1] at h
    have : st.m < g σ := by dsimp [H] at h; nlinarith [s.2]
    linarith [hσ_spec.2.1]
  -- 2. Show M' = sSup (g '' Icc st.τ σ) > st.M + 2.9 * H
  set M' := sSup (g '' Icc st.τ σ)
  have hM'_gt : st.M + 2.9 * H < M' := by
    have h1_mem : st.τ + H2 * 1 ∈ Icc st.τ σ := ⟨le_add_right le_rfl, le_of_lt hσ_gt1⟩
    have hg1 := (abs_lt.mp (hB 1 (by norm_num))).1
    push_cast at hg1
    rw [hp01 1 (by norm_num) (by norm_num)] at hg1
    have hle := le_csSup (isCompact_Icc.image hg).bddAbove ⟨st.τ + H2 * 1, h1_mem, rfl⟩
    linarith
  -- 3. Show b' = hitAbove g σ st.M satisfies b' ≤ st.τ + H2 * 3 and m' > st.m - 0.3 * H
  have hg3_gt : st.M < g (st.τ + H2 * 3) := by
    have h := (abs_lt.mp (hB 3 (by norm_num))).1
    push_cast at h
    rw [hp23 3 (by norm_num) (by norm_num)] at h; linarith
  have hσ_le3 : σ ≤ st.τ + H2 * 3 :=
    le_trans hσ_le2 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _)
  have hb'_ne : {s : ℝ≥0 | σ ≤ s ∧ st.M ≤ g s}.Nonempty :=
    ⟨st.τ + H2 * 3, hσ_le3, le_of_lt hg3_gt⟩
  set b' := hitAbove g σ st.M
  have hb'_spec := hitAbove_spec hg σ st.M hb'_ne
  have hb'_le3 : b' ≤ st.τ + H2 * 3 := csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hσ_le3, le_of_lt hg3_gt⟩
  have hb'_ge2 : st.τ + H2 * 2 < b' ∨ σ ≤ b' := Or.inr hb'_spec.1
  -- Show on ALL of [st.τ, st.τ + H2 * 3], g t > st.m - 0.3 * H, so m' > st.m - 0.3 * H!
  have hlb_03 : ∀ t ∈ Icc st.τ (st.τ + H2 * 3), st.m - 0.3 * H < g t := by
    intro t ht
    obtain ⟨s, hs4, hs_eq⟩ := hval t ht.1 (le_trans ht.2 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    have hs3 : (s : ℝ) ≤ 3 := by
      have := NNReal.coe_le_coe.mpr ht.2
      rw [hs_eq] at this; push_cast at this
      have hH2_r : (0 : ℝ) < (H2 : ℝ) := hH2_pos
      nlinarith
    have h := (abs_lt.mp (hB s hs4)).1
    rw [← hs_eq] at h
    have hp_ge : -1.2 ≤ pwLinear4 slopesFalse (s : ℝ) := by
      by_cases h1 : (s : ℝ) ≤ 1
      · rw [hp01 (s : ℝ) (NNReal.coe_nonneg s) h1]; linarith [s.2]
      · by_cases h2 : (s : ℝ) ≤ 2
        · rw [hp12 (s : ℝ) (le_of_not_ge h1) h2]; linarith
        · rw [hp23 (s : ℝ) (le_of_not_ge h2) hs3]; linarith
    dsimp [H] at h ⊢; nlinarith
  set m' := sInf (g '' Icc σ b')
  have hm'_gt : st.m - 0.3 * H < m' := by
    obtain ⟨tmin, htmin_mem, htmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨σ, le_rfl, hb'_spec.1⟩ hg.continuousOn
    have hinf : m' = g tmin :=
      le_antisymm (csInf_le (isCompact_Icc.image hg).bddBelow ⟨tmin, htmin_mem, rfl⟩)
        (le_csInf ⟨g σ, σ, ⟨le_rfl, hb'_spec.1⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact htmin ht))
    rw [hinf]
    exact hlb_03 tmin ⟨le_trans hσ_spec.1 htmin_mem.1, le_trans htmin_mem.2 hb'_le3⟩
  have hb'_gt2 : st.τ + H2 * 2 < b' := by
    by_contra hle
    have hb'_le2 : b' ≤ st.τ + H2 * 2 := not_lt.mp hle
    obtain ⟨sσ, hsσ4, hsσ_eq⟩ := hval σ hσ_spec.1 (le_trans hσ_le2 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    obtain ⟨sb, hsb4, hsb_eq⟩ := hval b' (le_trans hσ_spec.1 hb'_spec.1) (le_trans hb'_le2 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    have hH2_r : (0 : ℝ) < (H2 : ℝ) := hH2_pos
    have hsσ_gt1 : 1 < (sσ : ℝ) := by
      have := NNReal.coe_lt_coe.mpr hσ_gt1
      rw [hsσ_eq] at this; push_cast at this
      nlinarith
    have hsσ_le_sb : (sσ : ℝ) ≤ (sb : ℝ) := by
      have hle' : (σ : ℝ) ≤ (b' : ℝ) := NNReal.coe_le_coe.mpr hb'_spec.1
      rw [hsb_eq, hsσ_eq] at hle'; push_cast at hle'
      nlinarith
    have hsb_le2 : (sb : ℝ) ≤ 2 := by
      have := NNReal.coe_le_coe.mpr hb'_le2
      rw [hsb_eq] at this; push_cast at this
      nlinarith
    have h1 := (abs_lt.mp (hB sσ hsσ4)).1
    have h2 := (abs_lt.mp (hB sb hsb4)).2
    rw [← hsσ_eq, hp12 (sσ : ℝ) (le_of_lt hsσ_gt1) (le_trans hsσ_le_sb hsb_le2)] at h1
    rw [← hsb_eq, hp12 (sb : ℝ) (le_of_lt (lt_of_lt_of_le hsσ_gt1 hsσ_le_sb)) hsb_le2] at h2
    have hgsig : g σ ≤ st.m := hσ_spec.2.1
    have hgb : st.M ≤ g b' := hb'_spec.2.1
    dsimp [H] at h1 h2; nlinarith
  -- 5. On [b', st.τ + H2 * 4] ⊆ [st.τ + H2 * 2, st.τ + H2 * 4], g < st.M + 0.3 * H < M' AND g(st.τ + H2 * 4) < m'!
  have hg4_lt : g (st.τ + H2 * 4) < m' := by
    have h := (abs_lt.mp (hB 4 le_rfl)).2
    push_cast at h
    rw [hp34 4 (by norm_num) (by norm_num)] at h
    dsimp [H] at h; linarith
  have hb'_le4 : b' ≤ st.τ + H2 * 4 :=
    le_trans hb'_le3 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _)
  have hτ'_ne : {s : ℝ≥0 | b' ≤ s ∧ (g s ≤ m' ∨ M' ≤ g s)}.Nonempty :=
    ⟨st.τ + H2 * 4, hb'_le4, Or.inl (le_of_lt hg4_lt)⟩
  set τ' := hitExit g b' m' M'
  have hτ'_spec := hitExit_spec hg b' m' M' hτ'_ne
  have hτ'_le4 : τ' ≤ st.τ + H2 * 4 :=
    csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hb'_le4, Or.inl (le_of_lt hg4_lt)⟩
  have hgτ'_lt : g τ' < M' := by
    obtain ⟨s, hs4, hs_eq⟩ := hval τ' (le_trans hσ_spec.1 (le_trans hb'_spec.1 hτ'_spec.1)) hτ'_le4
    have hH2_r : (0 : ℝ) < (H2 : ℝ) := hH2_pos
    have hs_ge2 : 2 ≤ (s : ℝ) := by
      have hle' : ((st.τ + H2 * 2 : ℝ≥0) : ℝ) ≤ (τ' : ℝ) :=
        NNReal.coe_le_coe.mpr (le_trans (le_of_lt hb'_gt2) hτ'_spec.1)
      rw [hs_eq] at hle'; push_cast at hle'
      nlinarith
    have h := (abs_lt.mp (hB s hs4)).2
    rw [← hs_eq] at h
    have hp_le : pwLinear4 slopesFalse (s : ℝ) ≤ 0.2 := by
      by_cases h3 : (s : ℝ) ≤ 3
      · rw [hp23 _ hs_ge2 h3]; linarith
      · rw [hp34 _ (le_of_not_ge h3) (NNReal.coe_le_coe.mpr hs4)]; linarith
    nlinarith
  dsimp [nextState]
  simp only [hbit, ↓reduceIte, decide_eq_false_iff_not]
  exact not_le.mpr hgτ'_lt

/-- If `st.bit = true` (`g st.τ = st.M`, `H = st.M - st.m > 0`) and the rescaled shifted path
lies within `0.1` of `γ₁` (`slopesTrue`) on `[0, 4]`, then `(nextState g st).bit = true`! -/
lemma tube_forces_bit_true_of_true {g : ℝ≥0 → ℝ} (hg : Continuous g) (st : RecState)
    (hbit : st.bit = true) (hgt : g st.τ = st.M) (hmM : st.m < st.M)
    (htube : ∀ s : ℝ≥0, s ≤ 4 →
      |(st.M - st.m)⁻¹ * (g (st.τ + ⟨(st.M - st.m) ^ 2, sq_nonneg _⟩ * s) - g st.τ) -
        pwLinear4 slopesTrue (s : ℝ)| < 0.1) :
    (nextState g st).bit = true := by
  set H : ℝ := st.M - st.m
  have hH : 0 < H := sub_pos.mpr hmM
  let H2 : ℝ≥0 := ⟨H ^ 2, sq_nonneg H⟩
  have hH2_pos : 0 < H2 := by change (0 : ℝ) < H ^ 2; positivity
  have hB : ∀ s : ℝ≥0, s ≤ 4 →
      |g (st.τ + H2 * s) - (st.M + H * pwLinear4 slopesTrue (s : ℝ))| < 0.1 * H := by
    intro s hs
    have h1 := htube s hs
    have h2 : H * |(st.M - st.m)⁻¹ * (g (st.τ + H2 * s) - g st.τ) - pwLinear4 slopesTrue (s : ℝ)| <
        H * 0.1 := mul_lt_mul_of_pos_left h1 hH
    rw [← abs_of_pos hH, ← abs_mul] at h2
    have heq : H * ((st.M - st.m)⁻¹ * (g (st.τ + H2 * s) - g st.τ) - pwLinear4 slopesTrue (s : ℝ)) =
        g (st.τ + H2 * s) - (st.M + H * pwLinear4 slopesTrue (s : ℝ)) := by
      have hH0 : H ≠ 0 := ne_of_gt hH
      rw [hgt]; field_simp [H, hH0]; ring
    rw [heq, abs_of_pos hH] at h2; linarith
  have hp01 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → pwLinear4 slopesTrue s = 0.5 * s := fun s _ hs => by
    simp [pwLinear4, slopesTrue, hs]
  have hp12 : ∀ s : ℝ, 1 ≤ s → s ≤ 2 → pwLinear4 slopesTrue s = 0.5 - 3.5 * (s - 1) := fun s hs1 hs2 => by
    unfold pwLinear4 slopesTrue
    by_cases h : s ≤ 1
    · have : s = 1 := le_antisymm h hs1; subst this; norm_num
    · simp only [h, hs2, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hp23 : ∀ s : ℝ, 2 ≤ s → s ≤ 3 → pwLinear4 slopesTrue s = -3 + 4 * (s - 2) := fun s hs2 hs3 => by
    unfold pwLinear4 slopesTrue
    have h1 : ¬ s ≤ 1 := by linarith
    by_cases h2 : s ≤ 2
    · have : s = 2 := le_antisymm h2 hs2; subst this; norm_num
    · simp only [h1, h2, hs3, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hval : ∀ t : ℝ≥0, st.τ ≤ t → t ≤ st.τ + H2 * 4 →
      ∃ s : ℝ≥0, s ≤ 4 ∧ t = st.τ + H2 * s := by
    intro t ht1 ht2
    refine ⟨(t - st.τ) / H2, ?_, ?_⟩
    · rw [div_le_iff₀ hH2_pos]
      have : t - st.τ ≤ H2 * 4 := tsub_le_iff_left.mpr ht2
      rwa [mul_comm]
    · rw [mul_div_cancel₀ _ (ne_of_gt hH2_pos), add_tsub_cancel_of_le ht1]
  -- 1. σ ∈ (st.τ + H2*1, st.τ + H2*2], and M' ≤ st.M + 0.6 * H
  have hg2_lt : g (st.τ + H2 * 2) < st.m := by
    have h := (abs_lt.mp (hB 2 (by norm_num))).2
    push_cast at h
    rw [hp12 2 (by norm_num) (by norm_num)] at h; dsimp [H] at h; linarith
  have hσ_ne : {s : ℝ≥0 | st.τ ≤ s ∧ g s ≤ st.m}.Nonempty :=
    ⟨st.τ + H2 * 2, le_add_right le_rfl, le_of_lt hg2_lt⟩
  set σ := hitBelow g st.τ st.m
  have hσ_spec := hitBelow_spec hg st.τ st.m hσ_ne
  have hσ_le2 : σ ≤ st.τ + H2 * 2 := csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨le_add_right le_rfl, le_of_lt hg2_lt⟩
  have hσ_gt1 : st.τ + H2 * 1 < σ := by
    by_contra hle
    obtain ⟨s, hs4, hs_eq⟩ := hval σ hσ_spec.1 (le_trans hσ_le2 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    have hs1 : (s : ℝ) ≤ 1 := by
      have := NNReal.coe_le_coe.mpr (not_lt.mp hle)
      rw [hs_eq] at this; push_cast at this
      have hH2_r : (0 : ℝ) < (H2 : ℝ) := hH2_pos; nlinarith only [this, hH2_r]
    have h := (abs_lt.mp (hB s hs4)).1
    rw [← hs_eq, hp01 (s : ℝ) (NNReal.coe_nonneg s) hs1] at h
    have : st.m < g σ := by dsimp [H] at h; nlinarith only [h, hH, s.2]
    linarith only [this, hσ_spec.2.1]
  set M' := sSup (g '' Icc st.τ σ)
  have hM'_lt : M' < st.M + 0.65 * H := by
    obtain ⟨tmax, htmax_mem, htmax⟩ := isCompact_Icc.exists_isMaxOn ⟨st.τ, le_rfl, hσ_spec.1⟩ hg.continuousOn
    have hsup : M' = g tmax :=
      le_antisymm (csSup_le ⟨g st.τ, st.τ, ⟨le_rfl, hσ_spec.1⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact htmax ht))
        (le_csSup (isCompact_Icc.image hg).bddAbove ⟨tmax, htmax_mem, rfl⟩)
    rw [hsup]
    obtain ⟨s, hs4, hs_eq⟩ := hval tmax htmax_mem.1 (le_trans (le_trans htmax_mem.2 hσ_le2)
      (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    have hs2 : (s : ℝ) ≤ 2 := by
      have := NNReal.coe_le_coe.mpr (le_trans htmax_mem.2 hσ_le2)
      rw [hs_eq] at this; push_cast at this
      have hH2_r : (0 : ℝ) < (H2 : ℝ) := hH2_pos; nlinarith only [this, hH2_r]
    have h := (abs_lt.mp (hB s hs4)).2
    rw [← hs_eq] at h
    have hp_le : pwLinear4 slopesTrue (s : ℝ) ≤ 0.5 := by
      by_cases h1 : (s : ℝ) ≤ 1
      · rw [hp01 (s : ℝ) (NNReal.coe_nonneg s) h1]; linarith only [h1]
      · rw [hp12 (s : ℝ) (le_of_not_ge h1) hs2]; linarith only [h1]
    nlinarith only [h, hp_le, hH]
  -- 2. Show b' > st.τ + H2 * 2, b' ≤ st.τ + H2 * 3, and m' < st.M - 2.9 * H!
  have hg3_gt : st.M + 0.9 * H < g (st.τ + H2 * 3) := by
    have h := (abs_lt.mp (hB 3 (by norm_num))).1
    push_cast at h
    rw [hp23 3 (by norm_num) (by norm_num)] at h; linarith
  have hσ_le3 : σ ≤ st.τ + H2 * 3 :=
    le_trans hσ_le2 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _)
  have hb'_ne : {s : ℝ≥0 | σ ≤ s ∧ st.M ≤ g s}.Nonempty :=
    ⟨st.τ + H2 * 3, hσ_le3, by linarith⟩
  set b' := hitAbove g σ st.M
  have hb'_spec := hitAbove_spec hg σ st.M hb'_ne
  have hb'_le3 : b' ≤ st.τ + H2 * 3 := csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hσ_le3, by linarith⟩
  have hb'_gt2 : st.τ + H2 * 2 < b' := by
    by_contra hle
    have hb'_le2 : b' ≤ st.τ + H2 * 2 := not_lt.mp hle
    obtain ⟨sσ, hsσ4, hsσ_eq⟩ := hval σ hσ_spec.1 (le_trans hσ_le2 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    obtain ⟨sb, hsb4, hsb_eq⟩ := hval b' (le_trans hσ_spec.1 hb'_spec.1) (le_trans hb'_le2 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    have hH2_r : (0 : ℝ) < (H2 : ℝ) := hH2_pos
    have hsσ_gt1 : 1 < (sσ : ℝ) := by
      have := NNReal.coe_lt_coe.mpr hσ_gt1
      rw [hsσ_eq] at this; push_cast at this; nlinarith only [this, hH2_r]
    have hsσ_le_sb : (sσ : ℝ) ≤ (sb : ℝ) := by
      have hle' : (σ : ℝ) ≤ (b' : ℝ) := NNReal.coe_le_coe.mpr hb'_spec.1
      rw [hsb_eq, hsσ_eq] at hle'; push_cast at hle'; nlinarith only [hle', hH2_r]
    have hsb_le2 : (sb : ℝ) ≤ 2 := by
      have := NNReal.coe_le_coe.mpr hb'_le2
      rw [hsb_eq] at this; push_cast at this; nlinarith only [this, hH2_r]
    have h1 := (abs_lt.mp (hB sσ hsσ4)).1
    have h2 := (abs_lt.mp (hB sb hsb4)).2
    rw [← hsσ_eq, hp12 (sσ : ℝ) (le_of_lt hsσ_gt1) (le_trans hsσ_le_sb hsb_le2)] at h1
    rw [← hsb_eq, hp12 (sb : ℝ) (le_of_lt (lt_of_lt_of_le hsσ_gt1 hsσ_le_sb)) hsb_le2] at h2
    have hgsig : g σ ≤ st.m := hσ_spec.2.1
    have hgb : st.M ≤ g b' := hb'_spec.2.1
    dsimp [H] at h1 h2; nlinarith only [h1, h2, hgsig, hgb, hsσ_le_sb, hmM]
  set m' := sInf (g '' Icc σ b')
  have hm'_lt : m' < st.M - 2.9 * H := by
    have h2_mem : st.τ + H2 * 2 ∈ Icc σ b' := ⟨hσ_le2, le_of_lt hb'_gt2⟩
    have hg2 := (abs_lt.mp (hB 2 (by norm_num))).2
    push_cast at hg2
    rw [hp12 2 (by norm_num) (by norm_num)] at hg2
    have hle := csInf_le (isCompact_Icc.image hg).bddBelow ⟨st.τ + H2 * 2, h2_mem, rfl⟩
    linarith
  -- 3. On [b', st.τ + H2 * 3], pwLinear4 slopesTrue is strictly increasing from pwLinear4(s_b') ≥ -0.1,
  -- so g > st.M - 0.2 * H > m', AND g(st.τ + H2 * 3) > M', so τ' ≤ st.τ + H2 * 3 and g τ' ≥ M'!
  have hτ'_ne : {s : ℝ≥0 | b' ≤ s ∧ (g s ≤ m' ∨ M' ≤ g s)}.Nonempty :=
    ⟨st.τ + H2 * 3, hb'_le3, Or.inr (by linarith)⟩
  set τ' := hitExit g b' m' M'
  have hτ'_spec := hitExit_spec hg b' m' M' hτ'_ne
  have hτ'_le3 : τ' ≤ st.τ + H2 * 3 :=
    csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hb'_le3, Or.inr (by linarith)⟩
  have hgτ'_gt : m' < g τ' := by
    obtain ⟨sb, hsb4, hsb_eq⟩ := hval b' (le_trans hσ_spec.1 hb'_spec.1) (le_trans hb'_le3
      (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    obtain ⟨sτ, hsτ4, hsτ_eq⟩ := hval τ' (le_trans hσ_spec.1 (le_trans hb'_spec.1 hτ'_spec.1))
      (le_trans hτ'_le3 (add_le_add_right (mul_le_mul_of_nonneg_left (by norm_num) (zero_le)) _))
    have hH2_r : (0 : ℝ) < (H2 : ℝ) := hH2_pos
    have hsb_gt2 : 2 < (sb : ℝ) := by
      have := NNReal.coe_lt_coe.mpr hb'_gt2
      rw [hsb_eq] at this; push_cast at this; nlinarith only [this, hH2_r]
    have hsb_le_sτ : (sb : ℝ) ≤ (sτ : ℝ) := by
      have hle' : (b' : ℝ) ≤ (τ' : ℝ) := NNReal.coe_le_coe.mpr hτ'_spec.1
      rw [hsτ_eq, hsb_eq] at hle'; push_cast at hle'; nlinarith only [hle', hH2_r]
    have hsτ_le3 : (sτ : ℝ) ≤ 3 := by
      have := NNReal.coe_le_coe.mpr hτ'_le3
      rw [hsτ_eq] at this; push_cast at this; nlinarith only [this, hH2_r]
    have h1 := (abs_lt.mp (hB sb hsb4)).2
    have h2 := (abs_lt.mp (hB sτ hsτ4)).1
    rw [← hsb_eq, hp23 (sb : ℝ) (le_of_lt hsb_gt2) (le_trans hsb_le_sτ hsτ_le3)] at h1
    rw [← hsτ_eq, hp23 (sτ : ℝ) (le_of_lt (lt_of_lt_of_le hsb_gt2 hsb_le_sτ)) hsτ_le3] at h2
    have hgb : st.M ≤ g b' := hb'_spec.2.1
    nlinarith only [h1, h2, hgb, hm'_lt, hH, hsb_le_sτ]
  have hgeM' : M' ≤ g τ' := hτ'_spec.2.1.resolve_left (not_le.mpr hgτ'_gt)
  dsimp [nextState]
  simp only [hbit, ↓reduceIte, decide_eq_true_eq]
  exact hgeM'

/-- Symmetry lemma: applying `nextState` to `-g` with flipped state negates `m, M` and flips `bit`
(when `g` is continuous and has strict separation at exit). Even simpler: directly state the
`st.bit = false` branch tube lemmas by negating `g`! -/
lemma tube_forces_bit_true_of_false {g : ℝ≥0 → ℝ} (hg_good : GoodPath g) (st : RecState)
    (hbit : st.bit = false) (hgt : g st.τ = st.m) (hmM : st.m < st.M)
    (htube : ∀ s : ℝ≥0, s ≤ 4 →
      |(st.M - st.m)⁻¹ * (g (st.τ + ⟨(st.M - st.m) ^ 2, sq_nonneg _⟩ * s) - g st.τ) -
        pwLinear4 (negSlopes slopesFalse) (s : ℝ)| < 0.1) :
    (nextState g st).bit = true := by
  have hg : Continuous g := hg_good.cont
  let g' : ℝ≥0 → ℝ := -g
  let st' : RecState := ⟨st.b, -st.M, -st.m, st.τ, true⟩
  have htube' : ∀ s : ℝ≥0, s ≤ 4 →
      |(st'.M - st'.m)⁻¹ * (g' (st'.τ + ⟨(st'.M - st'.m) ^ 2, sq_nonneg _⟩ * s) - g' st'.τ) -
        pwLinear4 slopesFalse (s : ℝ)| < 0.1 := by
    intro s hs
    have h1 := htube s hs
    rw [pwLinear4_neg] at h1
    have hdiff : st'.M - st'.m = st.M - st.m := by dsimp [st']; ring
    have heq : (st'.M - st'.m)⁻¹ * (g' (st'.τ + ⟨(st'.M - st'.m) ^ 2, sq_nonneg _⟩ * s) - g' st'.τ) -
        pwLinear4 slopesFalse (s : ℝ) =
        -((st.M - st.m)⁻¹ * (g (st.τ + ⟨(st.M - st.m) ^ 2, sq_nonneg _⟩ * s) - g st.τ) -
          -pwLinear4 slopesFalse (s : ℝ)) := by
      simp only [g', Pi.neg_apply, st', hdiff]; ring
    rw [heq, abs_neg]; exact h1
  have hres := tube_forces_bit_false_of_true (hg.neg : Continuous g') st' rfl (by simp [g', st', hgt])
    (neg_lt_neg hmM) htube'
  set σ := hitAbove g st.τ st.M
  set b' := hitBelow g σ st.m
  set m' := sInf (g '' Icc st.τ σ)
  set M' := sSup (g '' Icc σ b')
  have hσ_eq : hitBelow g' st'.τ st'.m = σ := by
    unfold hitBelow; dsimp [σ, hitAbove]; congr 1; ext s; simp [g', st']
  have hm'_eq : sSup (g' '' Icc st'.τ (hitBelow g' st'.τ st'.m)) = -m' := by
    rw [hσ_eq, show g' '' Icc st'.τ σ = -(g '' Icc st.τ σ) by
      ext y; simp only [g', st', mem_image, Set.mem_neg, Pi.neg_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
      · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by linarith⟩,
      Real.sSup_neg]
  have hb'_eq : hitAbove g' (hitBelow g' st'.τ st'.m) st'.M = b' := by
    rw [hσ_eq]; unfold hitAbove; dsimp [b', hitBelow]; congr 1; ext s; simp [g', st']
  have hM'_eq : sInf (g' '' Icc (hitBelow g' st'.τ st'.m) (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)) = -M' := by
    rw [hb'_eq, hσ_eq, show g' '' Icc σ b' = -(g '' Icc σ b') by
      ext y; simp only [g', mem_image, Set.mem_neg, Pi.neg_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
      · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by linarith⟩,
      Real.sInf_neg]
  have hτ'_eq : hitExit g' (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)
        (sInf (g' '' Icc (hitBelow g' st'.τ st'.m) (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)))
        (sSup (g' '' Icc st'.τ (hitBelow g' st'.τ st'.m))) = hitExit g b' m' M' := by
    rw [hM'_eq, hm'_eq, hb'_eq]
    unfold hitExit; congr 1; ext s
    simp only [g', Pi.neg_apply, mem_ofPred_eq, neg_le_neg_iff, or_comm]
  dsimp [nextState] at hres ⊢
  simp only [hbit, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  simp only [st', ↓reduceIte, decide_eq_false_iff_not] at hres
  change ¬ sSup (g' '' Icc st'.τ (hitBelow g' st'.τ st'.m)) ≤
    g' (hitExit g' (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)
      (sInf (g' '' Icc (hitBelow g' st'.τ st'.m) (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)))
      (sSup (g' '' Icc st'.τ (hitBelow g' st'.τ st'.m)))) at hres
  rw [hτ'_eq, hm'_eq] at hres
  have hlt_m' : m' < g (hitExit g b' m' M') := by
    simp only [g', Pi.neg_apply] at hres; linarith
  have hτ'_ne : {s : ℝ≥0 | b' ≤ s ∧ (g s ≤ m' ∨ M' ≤ g s)}.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg_good _ _
    exact ⟨s, hs1, Or.inr (le_of_lt hs2)⟩
  exact (hitExit_spec hg _ _ _ hτ'_ne).2.1.resolve_left (not_le.mpr hlt_m')

lemma tube_forces_bit_false_of_false {g : ℝ≥0 → ℝ} (hg_good : GoodPath g) (st : RecState)
    (hbit : st.bit = false) (hgt : g st.τ = st.m) (hmM : st.m < st.M)
    (htube : ∀ s : ℝ≥0, s ≤ 4 →
      |(st.M - st.m)⁻¹ * (g (st.τ + ⟨(st.M - st.m) ^ 2, sq_nonneg _⟩ * s) - g st.τ) -
        pwLinear4 (negSlopes slopesTrue) (s : ℝ)| < 0.1) :
    (nextState g st).bit = false := by
  have hg : Continuous g := hg_good.cont
  let g' : ℝ≥0 → ℝ := -g
  let st' : RecState := ⟨st.b, -st.M, -st.m, st.τ, true⟩
  have htube' : ∀ s : ℝ≥0, s ≤ 4 →
      |(st'.M - st'.m)⁻¹ * (g' (st'.τ + ⟨(st'.M - st'.m) ^ 2, sq_nonneg _⟩ * s) - g' st'.τ) -
        pwLinear4 slopesTrue (s : ℝ)| < 0.1 := by
    intro s hs
    have h1 := htube s hs
    rw [pwLinear4_neg] at h1
    have hdiff : st'.M - st'.m = st.M - st.m := by dsimp [st']; ring
    have heq : (st'.M - st'.m)⁻¹ * (g' (st'.τ + ⟨(st'.M - st'.m) ^ 2, sq_nonneg _⟩ * s) - g' st'.τ) -
        pwLinear4 slopesTrue (s : ℝ) =
        -((st.M - st.m)⁻¹ * (g (st.τ + ⟨(st.M - st.m) ^ 2, sq_nonneg _⟩ * s) - g st.τ) -
          -pwLinear4 slopesTrue (s : ℝ)) := by
      simp only [g', Pi.neg_apply, st', hdiff]; ring
    rw [heq, abs_neg]; exact h1
  have hres := tube_forces_bit_true_of_true (hg.neg : Continuous g') st' rfl (by simp [g', st', hgt])
    (neg_lt_neg hmM) htube'
  set σ := hitAbove g st.τ st.M
  set b' := hitBelow g σ st.m
  set m' := sInf (g '' Icc st.τ σ)
  set M' := sSup (g '' Icc σ b')
  have hσ_eq : hitBelow g' st'.τ st'.m = σ := by
    unfold hitBelow; dsimp [σ, hitAbove]; congr 1; ext s; simp [g', st']
  have hm'_eq : sSup (g' '' Icc st'.τ (hitBelow g' st'.τ st'.m)) = -m' := by
    rw [hσ_eq, show g' '' Icc st'.τ σ = -(g '' Icc st.τ σ) by
      ext y; simp only [g', st', mem_image, Set.mem_neg, Pi.neg_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
      · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by linarith⟩,
      Real.sSup_neg]
  have hb'_eq : hitAbove g' (hitBelow g' st'.τ st'.m) st'.M = b' := by
    rw [hσ_eq]; unfold hitAbove; dsimp [b', hitBelow]; congr 1; ext s; simp [g', st']
  have hM'_eq : sInf (g' '' Icc (hitBelow g' st'.τ st'.m) (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)) = -M' := by
    rw [hb'_eq, hσ_eq, show g' '' Icc σ b' = -(g '' Icc σ b') by
      ext y; simp only [g', mem_image, Set.mem_neg, Pi.neg_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
      · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by linarith⟩,
      Real.sInf_neg]
  have hτ'_eq : hitExit g' (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)
        (sInf (g' '' Icc (hitBelow g' st'.τ st'.m) (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)))
        (sSup (g' '' Icc st'.τ (hitBelow g' st'.τ st'.m))) = hitExit g b' m' M' := by
    rw [hM'_eq, hm'_eq, hb'_eq]
    unfold hitExit; congr 1; ext s
    simp only [g', Pi.neg_apply, mem_ofPred_eq, neg_le_neg_iff, or_comm]
  dsimp [nextState] at hres ⊢
  simp only [hbit, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
  simp only [st', ↓reduceIte, decide_eq_true_eq] at hres
  change sSup (g' '' Icc st'.τ (hitBelow g' st'.τ st'.m)) ≤
    g' (hitExit g' (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)
      (sInf (g' '' Icc (hitBelow g' st'.τ st'.m) (hitAbove g' (hitBelow g' st'.τ st'.m) st'.M)))
      (sSup (g' '' Icc st'.τ (hitBelow g' st'.τ st'.m)))) at hres
  rw [hτ'_eq, hm'_eq] at hres
  have hle_m' : g (hitExit g b' m' M') ≤ m' := by
    simp only [g', Pi.neg_apply] at hres; linarith
  have hσ_ne : {s : ℝ≥0 | st.τ ≤ s ∧ st.M ≤ g s}.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg_good _ _; exact ⟨s, hs1, le_of_lt hs2⟩
  have hσ := hitAbove_spec hg st.τ st.M hσ_ne
  have hb'_ne : {s : ℝ≥0 | σ ≤ s ∧ g s ≤ st.m}.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg_good _ _; exact ⟨s, hs1, le_of_lt hs2⟩
  have hb' := hitBelow_spec hg σ st.m hb'_ne
  have hm'_lt_M' : m' < M' := by
    have h1 : m' ≤ st.m := by
      rw [← hgt]; exact csInf_le (isCompact_Icc.image hg).bddBelow ⟨st.τ, ⟨le_rfl, hσ.1⟩, rfl⟩
    have h2 : st.M ≤ M' :=
      le_trans hσ.2.1 (le_csSup (isCompact_Icc.image hg).bddAbove ⟨σ, ⟨le_rfl, hb'.1⟩, rfl⟩)
    linarith
  exact not_le.mpr (lt_of_le_of_lt hle_m' hm'_lt_M')

/-- At every step `k`, `g (recSeq g a₀ b₀ k).τ` hits the boundary EXACTLY: `= M` if `bit = true`, `= m` if `bit = false`. -/
lemma hitExit_eq_of_mem_Icc {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) (lo hi : ℝ)
    (hlo : lo ≤ g t) (hhi : g t ≤ hi)
    (hne : {s : ℝ≥0 | t ≤ s ∧ (g s ≤ lo ∨ hi ≤ g s)}.Nonempty) :
    (g (hitExit g t lo hi) ≤ lo → g (hitExit g t lo hi) = lo) ∧
    (hi ≤ g (hitExit g t lo hi) → g (hitExit g t lo hi) = hi) := by
  obtain ⟨ht, _, hstrict⟩ := hitExit_spec hg t lo hi hne
  constructor
  · intro hle
    by_contra hne_lo
    have hlt_lo : g (hitExit g t lo hi) < lo := lt_of_le_of_ne hle hne_lo
    have ht_lt : t < hitExit g t lo hi := lt_of_le_of_ne ht fun h => by rw [← h] at hlt_lo; linarith
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (le_of_lt ht_lt) hg.continuousOn ⟨le_of_lt hlt_lo, hlo⟩
    have hslt : s < hitExit g t lo hi := lt_of_le_of_ne hs.2 fun h => by subst h; linarith
    linarith [(hstrict s hs.1 hslt).1]
  · intro hge
    by_contra hne_hi
    have hgt_hi : hi < g (hitExit g t lo hi) := lt_of_le_of_ne hge (Ne.symm hne_hi)
    have ht_lt : t < hitExit g t lo hi := lt_of_le_of_ne ht fun h => by rw [← h] at hgt_hi; linarith
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (le_of_lt ht_lt) hg.continuousOn ⟨hhi, le_of_lt hgt_hi⟩
    have hslt : s < hitExit g t lo hi := lt_of_le_of_ne hs.2 fun h => by subst h; linarith
    linarith [(hstrict s hs.1 hslt).2]

lemma recSeq_val_at_tau {g : ℝ≥0 → ℝ} (hg : GoodPath g) {a₀ b₀ : ℝ≥0} (hab : a₀ < b₀) :
    ∀ k : ℕ,
      let st := recSeq g a₀ b₀ k
      (st.bit = true → g st.τ = st.M) ∧ (st.bit = false → g st.τ = st.m) := by
  intro k
  have hinv := recSeq_invariants hg hab k
  cases k with
  | zero =>
    dsimp [recSeq, initState] at hinv ⊢
    have hne : {s : ℝ≥0 | b₀ ≤ s ∧ (g s ≤ sInf (g '' Icc a₀ b₀) ∨ sSup (g '' Icc a₀ b₀) ≤ g s)}.Nonempty := by
      obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg b₀ (sSup (g '' Icc a₀ b₀))
      exact ⟨s, hs1, Or.inr (le_of_lt hs2)⟩
    have hlo : sInf (g '' Icc a₀ b₀) ≤ g b₀ :=
      csInf_le (isCompact_Icc.image hg.cont).bddBelow ⟨b₀, ⟨le_of_lt hab, le_rfl⟩, rfl⟩
    have hhi : g b₀ ≤ sSup (g '' Icc a₀ b₀) :=
      le_csSup (isCompact_Icc.image hg.cont).bddAbove ⟨b₀, ⟨le_of_lt hab, le_rfl⟩, rfl⟩
    have heq := hitExit_eq_of_mem_Icc hg.cont b₀ _ _ hlo hhi hne
    exact ⟨fun h => heq.2 (hinv.2.2.2.2.2.1 h), fun h => heq.1 (hinv.2.2.2.2.2.2 h)⟩
  | succ k =>
    have hinv_k := recSeq_invariants hg hab k
    dsimp [recSeq, nextState] at hinv ⊢
    by_cases hbit : (recSeq g a₀ b₀ k).bit = true
    · simp only [hbit, ↓reduceIte] at hinv ⊢
      set st := recSeq g a₀ b₀ k
      have hσ_ne : {s : ℝ≥0 | st.τ ≤ s ∧ g s ≤ st.m}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ := hitBelow_spec hg.cont st.τ st.m hσ_ne
      set σ := hitBelow g st.τ st.m
      have hb'_ne : {s : ℝ≥0 | σ ≤ s ∧ st.M ≤ g s}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
      have hb' := hitAbove_spec hg.cont σ st.M hb'_ne
      have hgb' : g (hitAbove g σ st.M) = st.M :=
        hitAbove_eq_of_lt hg.cont σ st.M (lt_of_le_of_lt hσ.2.1 hinv_k.2.2.1) hb'_ne
      set b' := hitAbove g σ st.M
      set m' := sInf (g '' Icc σ b')
      set M' := sSup (g '' Icc st.τ σ)
      have hlo : m' ≤ g b' := csInf_le (isCompact_Icc.image hg.cont).bddBelow ⟨b', ⟨hb'.1, le_rfl⟩, rfl⟩
      have hhi : g b' ≤ M' := by
        rw [hgb']
        exact le_trans (hinv_k.2.2.2.2.2.1 hbit)
          (le_csSup (isCompact_Icc.image hg.cont).bddAbove ⟨st.τ, ⟨le_rfl, hσ.1⟩, rfl⟩)
      have hτ'_ne : {s : ℝ≥0 | b' ≤ s ∧ (g s ≤ m' ∨ M' ≤ g s)}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg _ _; exact ⟨s, hs1, Or.inr (le_of_lt hs2)⟩
      have heq := hitExit_eq_of_mem_Icc hg.cont b' m' M' hlo hhi hτ'_ne
      exact ⟨fun h => heq.2 (hinv.2.2.2.2.2.1 h), fun h => heq.1 (hinv.2.2.2.2.2.2 h)⟩
    · have hbf : (recSeq g a₀ b₀ k).bit = false := Bool.eq_false_iff.mpr hbit
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hinv ⊢
      set st := recSeq g a₀ b₀ k
      have hσ_ne : {s : ℝ≥0 | st.τ ≤ s ∧ st.M ≤ g s}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
      have hσ := hitAbove_spec hg.cont st.τ st.M hσ_ne
      set σ := hitAbove g st.τ st.M
      have hb'_ne : {s : ℝ≥0 | σ ≤ s ∧ g s ≤ st.m}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg _ _; exact ⟨s, hs1, le_of_lt hs2⟩
      have hb' := hitBelow_spec hg.cont σ st.m hb'_ne
      have hgb' : g (hitBelow g σ st.m) = st.m :=
        hitBelow_eq_of_gt hg.cont σ st.m (lt_of_lt_of_le hinv_k.2.2.1 hσ.2.1) hb'_ne
      set b' := hitBelow g σ st.m
      set m' := sInf (g '' Icc st.τ σ)
      set M' := sSup (g '' Icc σ b')
      have hlo : m' ≤ g b' := by
        rw [hgb']
        exact le_trans (csInf_le (isCompact_Icc.image hg.cont).bddBelow ⟨st.τ, ⟨le_rfl, hσ.1⟩, rfl⟩)
          (hinv_k.2.2.2.2.2.2 hbf)
      have hhi : g b' ≤ M' := le_csSup (isCompact_Icc.image hg.cont).bddAbove ⟨b', ⟨hb'.1, le_rfl⟩, rfl⟩
      have hτ'_ne : {s : ℝ≥0 | b' ≤ s ∧ (g s ≤ m' ∨ M' ≤ g s)}.Nonempty := by
        obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg _ _; exact ⟨s, hs1, Or.inr (le_of_lt hs2)⟩
      have heq := hitExit_eq_of_mem_Icc hg.cont b' m' M' hlo hhi hτ'_ne
      exact ⟨fun h => heq.2 (hinv.2.2.2.2.2.1 h), fun h => heq.1 (hinv.2.2.2.2.2.2 h)⟩


/-! ### Part 3: Measurability, Strong Markov Tube Decay, Fubini, and Main Theorem -/

/-- Almost every path of a standard Brownian motion is a `GoodPath`. -/
lemma ae_goodPath {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (h0 : ∀ ω, W 0 ω = 0) :
    ∀ᵐ ω ∂P, GoodPath (fun t => W t ω) := by
  filter_upwards [ae_unbounded_above hW, ae_unbounded_below hW, ae_noFlat hW,
    ae_denseLocalMax hW, ae_distinct_Icc_max hW h0] with ω h1 h2 h3 h4 h5
  exact ⟨hW.2.2.1 ω, h1, h2, h3, h4, h5⟩

/-- Almost every path has both `W · ω` and `-W · ω` satisfying `GoodPath`. -/
lemma ae_goodPath_both {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (h0 : ∀ ω, W 0 ω = 0) :
    ∀ᵐ ω ∂P, GoodPath (fun t => W t ω) ∧ GoodPath (fun t => -W t ω) :=
  (ae_goodPath hW h0).and (ae_goodPath (isBM_neg hW) (fun ω => by simp [h0 ω]))

/-! ### Deterministic `argmaxIcc` and its measurability -/

noncomputable def argmaxIcc (g : ℝ≥0 → ℝ) (a b : ℝ≥0) : ℝ≥0 :=
  sInf {t : ℝ≥0 | t ∈ Icc a b ∧ g t = sSup (g '' Icc a b)}

lemma argmaxIcc_mem {g : ℝ≥0 → ℝ} (hg : Continuous g) {a b : ℝ≥0} (hab : a ≤ b) :
    argmaxIcc g a b ∈ Icc a b ∧ g (argmaxIcc g a b) = sSup (g '' Icc a b) := by
  obtain ⟨tmax, htmax_mem, htmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hg.continuousOn
  have hsup : sSup (g '' Icc a b) = g tmax :=
    le_antisymm (csSup_le ⟨g a, a, ⟨le_rfl, hab⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact htmax ht))
      (le_csSup (isCompact_Icc.image hg).bddAbove ⟨tmax, htmax_mem, rfl⟩)
  have hne : {t : ℝ≥0 | t ∈ Icc a b ∧ g t = sSup (g '' Icc a b)}.Nonempty :=
    ⟨tmax, htmax_mem, hsup.symm⟩
  have hcl : IsClosed {t : ℝ≥0 | t ∈ Icc a b ∧ g t = sSup (g '' Icc a b)} :=
    isClosed_Icc.inter (isClosed_eq hg continuous_const)
  exact hcl.csInf_mem hne ⟨0, fun _ _ => zero_le⟩

lemma argmaxIcc_le_iff {g : ℝ≥0 → ℝ} (hg : Continuous g) {a b t : ℝ≥0}
    (hat : a ≤ t) (htb : t ≤ b) :
    argmaxIcc g a b ≤ t ↔ sSup (g '' Icc a t) = sSup (g '' Icc a b) := by
  have hab : a ≤ b := le_trans hat htb
  have hmem := argmaxIcc_mem hg hab
  constructor
  · intro hle
    apply le_antisymm
    · refine csSup_le ⟨g a, a, ⟨le_rfl, hat⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact le_csSup (isCompact_Icc.image hg).bddAbove ⟨s, ⟨hs.1, le_trans hs.2 htb⟩, rfl⟩
    · rw [← hmem.2]
      exact le_csSup (isCompact_Icc.image hg).bddAbove ⟨argmaxIcc g a b, ⟨hmem.1.1, hle⟩, rfl⟩
  · intro heq
    obtain ⟨tmax, htmax_mem, htmax⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hat⟩ hg.continuousOn
    have hsup_at : sSup (g '' Icc a t) = g tmax :=
      le_antisymm (csSup_le ⟨g a, a, ⟨le_rfl, hat⟩, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact htmax hs))
        (le_csSup (isCompact_Icc.image hg).bddAbove ⟨tmax, htmax_mem, rfl⟩)
    have hmem_t : tmax ∈ {s : ℝ≥0 | s ∈ Icc a b ∧ g s = sSup (g '' Icc a b)} :=
      ⟨⟨htmax_mem.1, le_trans htmax_mem.2 htb⟩, by rw [← heq, hsup_at]⟩
    have hle' : argmaxIcc g a b ≤ tmax := csInf_le ⟨0, fun _ _ => zero_le⟩ hmem_t
    exact le_trans hle' htmax_mem.2

/-- If `g` is a `GoodPath`, any maximizer of `g` on a rational interval `[q₁, q₂]` is unique,
hence equals `argmaxIcc g (Real.toNNReal q₁) (Real.toNNReal q₂)`. -/
lemma argmaxIcc_eq_of_goodPath_max {g : ℝ≥0 → ℝ} (hg : GoodPath g)
    {q₁ q₂ : ℚ} (hq1 : (0 : ℚ) ≤ q₁) (hq12 : q₁ < q₂)
    {t : ℝ≥0} (ht_mem : t ∈ Icc (Real.toNNReal q₁) (Real.toNNReal q₂))
    (ht_max : ∀ s ∈ Icc (Real.toNNReal q₁) (Real.toNNReal q₂), g s ≤ g t) :
    argmaxIcc g (Real.toNNReal q₁) (Real.toNNReal q₂) = t := by
  have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1
  have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans hq1_r (by exact_mod_cast le_of_lt hq12)
  have hab : Real.toNNReal q₁ ≤ Real.toNNReal q₂ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r, Real.coe_toNNReal _ hq2_r]
    exact_mod_cast le_of_lt hq12
  have hsup : sSup (g '' Icc (Real.toNNReal q₁) (Real.toNNReal q₂)) = g t :=
    le_antisymm (csSup_le ⟨g t, t, ht_mem, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ht_max s hs))
      (le_csSup (isCompact_Icc.image hg.cont).bddAbove ⟨t, ht_mem, rfl⟩)
  have hmem := argmaxIcc_mem hg.cont hab
  set t' := argmaxIcc g (Real.toNNReal q₁) (Real.toNNReal q₂)
  have hgt' : g t' = g t := hmem.2.trans hsup
  have ht'_le : t' ≤ t := csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨ht_mem, hsup.symm⟩
  by_contra hne
  have hlt : t' < t := lt_of_le_of_ne ht'_le hne
  have hlt_r : (t' : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlt
  obtain ⟨r₁, hr1_lo, hr1_hi⟩ := exists_rat_btwn hlt_r
  obtain ⟨r₂, hr2_lo, hr2_hi⟩ := exists_rat_btwn hr1_hi
  have hr1_nn : (0 : ℝ) ≤ (r₁ : ℝ) := le_trans t'.2 (le_of_lt hr1_lo)
  have hr2_nn : (0 : ℝ) ≤ (r₂ : ℝ) := le_trans hr1_nn (le_of_lt hr2_lo)
  have hq1_r1 : q₁ ≤ r₁ := by
    have : (q₁ : ℝ) ≤ (t' : ℝ) := by
      have := NNReal.coe_le_coe.mpr hmem.1.1; rwa [Real.coe_toNNReal _ hq1_r] at this
    exact_mod_cast le_of_lt (lt_of_le_of_lt this hr1_lo)
  have hr12 : r₁ < r₂ := by exact_mod_cast hr2_lo
  have hr2_q2 : r₂ ≤ q₂ := by
    have : (t : ℝ) ≤ (q₂ : ℝ) := by
      have := NNReal.coe_le_coe.mpr ht_mem.2; rwa [Real.coe_toNNReal _ hq2_r] at this
    exact_mod_cast le_of_lt (lt_of_lt_of_le hr2_hi this)
  have ht'_mem1 : t' ∈ Icc (Real.toNNReal q₁) (Real.toNNReal r₁) := by
    refine ⟨hmem.1.1, ?_⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr1_nn]; exact le_of_lt hr1_lo
  have ht_mem2 : t ∈ Icc (Real.toNNReal r₂) (Real.toNNReal q₂) := by
    refine ⟨?_, ht_mem.2⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr2_nn]; exact le_of_lt hr2_hi
  have hsup1 : sSup (g '' Icc (Real.toNNReal q₁) (Real.toNNReal r₁)) = g t := by
    apply le_antisymm
    · refine csSup_le ⟨g t', t', ht'_mem1, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hsr : s ≤ Real.toNNReal q₂ := le_trans hs.2 (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr1_nn, Real.coe_toNNReal _ hq2_r]
        exact_mod_cast le_trans (le_of_lt hr12) hr2_q2)
      exact ht_max s ⟨hs.1, hsr⟩
    · rw [← hgt']; exact le_csSup (isCompact_Icc.image hg.cont).bddAbove ⟨t', ht'_mem1, rfl⟩
  have hsup2 : sSup (g '' Icc (Real.toNNReal r₂) (Real.toNNReal q₂)) = g t := by
    apply le_antisymm
    · refine csSup_le ⟨g t, t, ht_mem2, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hsr : Real.toNNReal q₁ ≤ s := le_trans (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r, Real.coe_toNNReal _ hr2_nn]
        exact_mod_cast le_trans hq1_r1 (le_of_lt hr12)) hs.1
      exact ht_max s ⟨hsr, hs.2⟩
    · exact le_csSup (isCompact_Icc.image hg.cont).bddAbove ⟨t, ht_mem2, rfl⟩
  exact hg.distinctMax q₁ r₁ r₂ q₂ hq1 hq1_r1 hr12 hr2_q2 (by rw [hsup1, hsup2])

/-- `ω ↦ sSup ((fun t => W t ω) '' Icc a b)` is `filt W b`-measurable. -/
lemma measurable_sSup_Icc_filt {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun t => W t ω) {a b : ℝ≥0} (hab : a ≤ b) :
    Measurable[filt W b] (fun ω => sSup ((fun t => W t ω) '' Icc a b)) := by
  refine measurable_of_Iic fun y => ?_
  have heq : (fun ω => sSup ((fun t => W t ω) '' Icc a b)) ⁻¹' Iic y =
      ({ω | W a ω ≤ y} ∩ {ω | W b ω ≤ y}) ∩
      ⋂ q : {q : ℚ // a ≤ Real.toNNReal q ∧ Real.toNNReal q ≤ b},
        {ω | W (Real.toNNReal q.1) ω ≤ y} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h
      have hbdd : BddAbove ((fun t => W t ω) '' Icc a b) := (isCompact_Icc.image (hcont ω)).bddAbove
      exact ⟨⟨le_trans (le_csSup hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩) h,
              le_trans (le_csSup hbdd ⟨b, ⟨hab, le_rfl⟩, rfl⟩) h⟩,
             fun q => le_trans (le_csSup hbdd ⟨Real.toNNReal q.1, q.2, rfl⟩) h⟩
    · rintro ⟨⟨ha, hb⟩, hq⟩
      refine csSup_le ⟨W a ω, a, ⟨le_rfl, hab⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsa : s = a
      · subst hsa; exact ha
      · by_cases hsb : s = b
        · subst hsb; exact hb
        · have hlt_a : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
          have hlt_b : s < b := lt_of_le_of_ne hs.2 hsb
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp (hcont ω).continuousAt ε hε
          let lo : ℝ := max (a : ℝ) ((s : ℝ) - δ / 2)
          let hi : ℝ := min (b : ℝ) ((s : ℝ) + δ / 2)
          have hlohi : lo < hi := by
            simp only [lo, hi, max_lt_iff, lt_min_iff]
            exact ⟨⟨NNReal.coe_lt_coe.mpr (lt_trans hlt_a hlt_b), by linarith⟩,
                   ⟨by linarith [NNReal.coe_lt_coe.mpr hlt_b], by linarith⟩⟩
          obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlohi
          have hq_r : (0 : ℝ) ≤ (q : ℝ) := le_trans a.2 (le_trans (le_max_left _ _) (le_of_lt hqlo))
          have hqa : a ≤ Real.toNNReal q := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
            exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hqlo)
          have hqb : Real.toNNReal q ≤ b := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
            exact le_of_lt (lt_of_lt_of_le hqhi (min_le_left _ _))
          have hdist : dist (Real.toNNReal q) s < δ := by
            rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_r, abs_lt]
            constructor <;> linarith [le_max_right (a : ℝ) ((s : ℝ) - δ / 2),
              min_le_right (b : ℝ) ((s : ℝ) + δ / 2)]
          have hgd : |W (Real.toNNReal q) ω - W s ω| < ε := by simpa [Real.dist_eq] using hc hdist
          linarith [(abs_lt.mp hgd).1, hq ⟨q, hqa, hqb⟩]
  rw [heq]
  refine ((measurableSet_le (measurable_filt_eval W hab) measurable_const).inter
    (measurableSet_le (measurable_filt_eval W le_rfl) measurable_const)).inter ?_
  exact MeasurableSet.iInter fun q =>
    measurableSet_le (measurable_filt_eval W q.2.2) measurable_const

/-- `ω ↦ argmaxIcc (fun t => W t ω) a b` is `filt W b`-measurable. -/
lemma measurable_argmaxIcc_filt {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun t => W t ω) {a b : ℝ≥0} (hab : a ≤ b) :
    Measurable[filt W b] (fun ω => argmaxIcc (fun t => W t ω) a b) := by
  letI : MeasurableSpace Ω := filt W b
  refine measurable_of_Iic fun t => ?_
  by_cases hta : t < a
  · have : (fun ω => argmaxIcc (fun s => W s ω) a b) ⁻¹' Iic t = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hta (argmaxIcc_mem (hcont ω) hab).1.1
    rw [this]; exact MeasurableSet.empty
  · by_cases hbt : b ≤ t
    · have : (fun ω => argmaxIcc (fun s => W s ω) a b) ⁻¹' Iic t = univ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact le_trans (argmaxIcc_mem (hcont ω) hab).1.2 hbt
      rw [this]; exact MeasurableSet.univ
    · have hat : a ≤ t := not_lt.mp hta
      have htb : t ≤ b := le_of_lt (not_le.mp hbt)
      have heq : (fun ω => argmaxIcc (fun s => W s ω) a b) ⁻¹' Iic t =
          {ω | sSup ((fun s => W s ω) '' Icc a t) = sSup ((fun s => W s ω) '' Icc a b)} := by
        ext ω; exact argmaxIcc_le_iff (hcont ω) hat htb
      rw [heq]
      have hm1 : Measurable[filt W b] (fun ω => sSup ((fun s => W s ω) '' Icc a t)) :=
        (measurable_sSup_Icc_filt hcont hat).mono (filt_mono W htb) le_rfl
      have hm2 : Measurable[filt W b] (fun ω => sSup ((fun s => W s ω) '' Icc a b)) :=
        measurable_sSup_Icc_filt hcont hab
      exact measurableSet_eq_fun hm1 hm2

/-! ### `ℝ≥0∞`-valued stopping times after `q₄` and `recSeqTop` -/

/-- `τ : Ω → ℝ≥0∞` is adapted after `q₄` if for every `t ≥ q₄` and `r ≤ t`, `{τ ≤ r} ∈ filt W t`. -/
def StoppingAfter {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (q₄ : ℝ≥0) (τ : Ω → ℝ≥0∞) : Prop :=
  ∀ t : ℝ≥0, q₄ ≤ t → ∀ r : ℝ≥0, r ≤ t → MeasurableSet[filt W t] {ω | τ ω ≤ (r : ℝ≥0∞)}

/-- `X : Ω → α` is measurable at `τ` after `q₄` if for every `t ≥ q₄`, `X` restricted to `{τ ≤ t}`
is `filt W t`-measurable. -/
def MeasurableAfter {Ω : Type} {α : Type*} [MeasurableSpace α]
    (W : ℝ≥0 → Ω → ℝ) (q₄ : ℝ≥0) (τ : Ω → ℝ≥0∞) (X : Ω → α) : Prop :=
  ∀ t : ℝ≥0, q₄ ≤ t → ∀ s : Set α, MeasurableSet s →
    MeasurableSet[filt W t] ({ω | X ω ∈ s} ∩ {ω | τ ω ≤ (t : ℝ≥0∞)})

lemma stoppingAfter_lt {Ω : Type} {W : ℝ≥0 → Ω → ℝ} {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞}
    (hτ : StoppingAfter W q₄ τ) {t r : ℝ≥0} (hq : q₄ ≤ t) (hrt : r ≤ t) :
    MeasurableSet[filt W t] {ω | τ ω < (r : ℝ≥0∞)} := by
  have heq : {ω | τ ω < (r : ℝ≥0∞)} =
      ⋃ q : {q : ℚ // (0 : ℚ) ≤ q ∧ Real.toNNReal q < r},
        {ω | τ ω ≤ (Real.toNNReal q.1 : ℝ≥0∞)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      have hne : τ ω ≠ ⊤ := ne_top_of_lt hlt
      have hlt_nn : (τ ω).toNNReal < r := by
        rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hne]; exact hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt_nn)
      have hq_r : (0 : ℝ) ≤ (q : ℝ) := le_trans ((τ ω).toNNReal).2 (le_of_lt hq1)
      have hq_nn : (0 : ℚ) ≤ q := by exact_mod_cast hq_r
      have hqr : Real.toNNReal q < r := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq_r]; exact hq2
      refine ⟨⟨q, hq_nn, hqr⟩, ?_⟩
      rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
      exact le_of_lt hq1
    · rintro ⟨q, hle⟩
      exact lt_of_le_of_lt hle (ENNReal.coe_lt_coe.mpr q.2.2)
  rw [heq]
  exact MeasurableSet.iUnion fun q => hτ t hq (Real.toNNReal q.1) (le_trans (le_of_lt q.2.2) hrt)

lemma stoppingAfter_of_filt {Ω : Type} {W : ℝ≥0 → Ω → ℝ} {q₄ : ℝ≥0} {X : Ω → ℝ≥0}
    (hX : Measurable[filt W q₄] X) :
    StoppingAfter W q₄ (fun ω => (X ω : ℝ≥0∞)) := by
  intro t hq r _
  have heq : {ω | (X ω : ℝ≥0∞) ≤ (r : ℝ≥0∞)} = X ⁻¹' Iic r := by
    ext ω; simp [ENNReal.coe_le_coe]
  rw [heq]
  exact filt_mono W hq _ (measurableSet_Iic.preimage hX)

lemma measurableAfter_of_filt {Ω : Type} {α : Type*} [MeasurableSpace α]
    {W : ℝ≥0 → Ω → ℝ} {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞} {X : Ω → α}
    (hτ : StoppingAfter W q₄ τ) (hX : Measurable[filt W q₄] X) :
    MeasurableAfter W q₄ τ X := by
  intro t hq s hs
  exact (filt_mono W hq _ (hs.preimage hX)).inter (hτ t hq t le_rfl)

lemma measurableAfter_mono {Ω : Type} {α : Type*} [MeasurableSpace α]
    {W : ℝ≥0 → Ω → ℝ} {q₄ : ℝ≥0} {τ₁ τ₂ : Ω → ℝ≥0∞} {X : Ω → α}
    (hτ₂ : StoppingAfter W q₄ τ₂) (hle : ∀ ω, τ₁ ω ≤ τ₂ ω)
    (hX : MeasurableAfter W q₄ τ₁ X) :
    MeasurableAfter W q₄ τ₂ X := by
  intro t hq s hs
  have heq : {ω | X ω ∈ s} ∩ {ω | τ₂ ω ≤ (t : ℝ≥0∞)} =
      ({ω | X ω ∈ s} ∩ {ω | τ₁ ω ≤ (t : ℝ≥0∞)}) ∩ {ω | τ₂ ω ≤ (t : ℝ≥0∞)} := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans (hle ω) h2⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  rw [heq]
  exact (hX t hq s hs).inter (hτ₂ t hq t le_rfl)

lemma measurable_toReal_trunc_filt {Ω : Type} {W : ℝ≥0 → Ω → ℝ} {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞}
    (hτ : StoppingAfter W q₄ τ) {t : ℝ≥0} (hq : q₄ ≤ t) :
    Measurable[filt W t] (fun ω => if τ ω ≤ (t : ℝ≥0∞) then (τ ω).toNNReal else 0) := by
  refine measurable_of_Iic fun r => ?_
  by_cases hrt : t ≤ r
  · have : (fun ω => if τ ω ≤ (t : ℝ≥0∞) then (τ ω).toNNReal else 0) ⁻¹' Iic r = univ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      split_ifs with h
      · have : (τ ω).toNNReal ≤ t := by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h)]
          exact h
        exact le_trans this hrt
      · exact zero_le
    rw [this]; exact MeasurableSet.univ
  · have hr_lt : r < t := not_le.mp hrt
    have heq : (fun ω => if τ ω ≤ (t : ℝ≥0∞) then (τ ω).toNNReal else 0) ⁻¹' Iic r =
        {ω | τ ω ≤ (r : ℝ≥0∞)} ∪ {ω | τ ω ≤ (t : ℝ≥0∞)}ᶜ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_compl_iff]
      by_cases h : τ ω ≤ (t : ℝ≥0∞)
      · simp only [h, ↓reduceIte, not_true_eq_false, or_false]
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h)]
      · simp only [h, ↓reduceIte, zero_le, not_false_eq_true, or_true]
    rw [heq]
    exact (hτ t hq r (le_of_lt hr_lt)).union (hτ t hq t le_rfl).compl

lemma measurable_real_of_measurableAfter {Ω : Type} {W : ℝ≥0 → Ω → ℝ} {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞}
    {X : Ω → ℝ} (hτ : StoppingAfter W q₄ τ) (hX : MeasurableAfter W q₄ τ X)
    {t : ℝ≥0} (hq : q₄ ≤ t) :
    Measurable[filt W t] (fun ω => if τ ω ≤ (t : ℝ≥0∞) then X ω else 0) := by
  classical
  letI : MeasurableSpace Ω := filt W t
  intro s hs
  have heq : (fun ω => if τ ω ≤ (t : ℝ≥0∞) then X ω else 0) ⁻¹' s =
      ({ω | X ω ∈ s} ∩ {ω | τ ω ≤ (t : ℝ≥0∞)}) ∪
      (if (0 : ℝ) ∈ s then {ω | τ ω ≤ (t : ℝ≥0∞)}ᶜ else ∅) := by
    ext ω; simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq]
    by_cases h : τ ω ≤ (t : ℝ≥0∞)
    · simp only [h, ↓reduceIte, and_true]
      split_ifs <;> simp [h]
    · simp only [h, ↓reduceIte, and_false, false_or]
      split_ifs with h0 <;> simp [h, h0]
  rw [heq]
  refine (hX t hq s hs).union ?_
  split_ifs
  · exact (hτ t hq t le_rfl).compl
  · exact MeasurableSet.empty

/-- Sampling a continuous adapted process `W` at a stopping time `τ` (truncated at `t ≥ q₄`)
is `filt W t`-measurable, proved by finite dyadic approximation. -/
lemma measurable_sample_trunc_filt {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞}
    (hτ : StoppingAfter W q₄ τ) {t : ℝ≥0} (hq : q₄ ≤ t) :
    Measurable[filt W t] (fun ω => if τ ω ≤ (t : ℝ≥0∞) then W (τ ω).toNNReal ω else 0) := by
  let f : ℕ → Ω → ℝ := fun n ω =>
    if τ ω ≤ (t : ℝ≥0∞) then
      let k : ℕ := ⌊(2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ)⌋₊
      let s : ℝ≥0 := min t ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)
      W s ω
    else 0
  have hf_meas : ∀ n : ℕ, Measurable[filt W t] (f n) := by
    intro n
    let M : ℕ := ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊
    let c : ℕ → ℝ≥0 := fun k => min t ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)
    have hf_eq : f n = fun ω =>
        ∑ k ∈ Finset.range (M + 1),
          (if τ ω ≤ (t : ℝ≥0∞) ∧ ⌊(2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ)⌋₊ = k then W (c k) ω else 0) := by
      ext ω
      by_cases h : τ ω ≤ (t : ℝ≥0∞)
      · have hle_t : ((τ ω).toNNReal : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h)]
          exact h)
        have hk_le : ⌊(2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ)⌋₊ ≤ M :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left hle_t (by positivity))
        have hk_mem : ⌊(2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ)⌋₊ ∈ Finset.range (M + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
        rw [Finset.sum_eq_single ⌊(2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ)⌋₊]
        · simp [f, c, h]
        · intro k _ hne; simp [h, hne.symm]
        · intro hnm; exact absurd hk_mem hnm
      · simp [f, h]
    rw [hf_eq]
    refine Finset.measurable_sum _ fun k _ => ?_
    have hset : MeasurableSet[filt W t]
        {ω | τ ω ≤ (t : ℝ≥0∞) ∧ ⌊(2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ)⌋₊ = k} := by
      have htrunc := measurable_toReal_trunc_filt hτ hq
      have hfloor_m : Measurable[filt W t] (fun ω =>
          ⌊(2 : ℝ) ^ n * ((if τ ω ≤ (t : ℝ≥0∞) then (τ ω).toNNReal else 0 : ℝ≥0) : ℝ)⌋₊) :=
        Nat.measurable_floor.comp (measurable_const.mul (NNReal.continuous_coe.measurable.comp htrunc))
      have heq_s : {ω | τ ω ≤ (t : ℝ≥0∞) ∧ ⌊(2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ)⌋₊ = k} =
          {ω | τ ω ≤ (t : ℝ≥0∞)} ∩
          {ω | ⌊(2 : ℝ) ^ n * ((if τ ω ≤ (t : ℝ≥0∞) then (τ ω).toNNReal else 0 : ℝ≥0) : ℝ)⌋₊ = k} := by
        ext ω; simp only [mem_ofPred_eq, mem_inter_iff]
        by_cases h : τ ω ≤ (t : ℝ≥0∞) <;> simp [h]
      rw [heq_s]
      exact (hτ t hq t le_rfl).inter (measurableSet_eq_fun hfloor_m measurable_const)
    exact Measurable.ite hset (measurable_filt_eval W (min_le_left _ _)) measurable_const
  have hf_tend : ∀ ω, Tendsto (fun n => f n ω) atTop
      (𝓝 (if τ ω ≤ (t : ℝ≥0∞) then W (τ ω).toNNReal ω else 0)) := by
    intro ω
    by_cases h : τ ω ≤ (t : ℝ≥0∞)
    · simp only [f, h, ↓reduceIte]
      have hle_t : (τ ω).toNNReal ≤ t := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h)]
        exact h
      refine ((hcont ω).tendsto (τ ω).toNNReal).comp ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      let k : ℕ := ⌊(2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ)⌋₊
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hk_le : (k : ℝ) / (2 : ℝ) ^ n ≤ ((τ ω).toNNReal : ℝ) := by
        rw [div_le_iff₀ h2pos, mul_comm]; exact Nat.floor_le (by positivity)
      have hk_gt : ((τ ω).toNNReal : ℝ) - 1 / (2 : ℝ) ^ n < (k : ℝ) / (2 : ℝ) ^ n := by
        have h1 : (2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ) < (k : ℝ) + 1 :=
          Nat.lt_floor_add_one ((2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ))
        rw [lt_div_iff₀ h2pos]
        have hmul : (((τ ω).toNNReal : ℝ) - 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n =
            (2 : ℝ) ^ n * ((τ ω).toNNReal : ℝ) - 1 := by field_simp
        linarith
      have hmin_eq : min t ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) = (k : ℝ≥0) / (2 : ℝ≥0) ^ n := by
        apply min_eq_right
        rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
        exact le_trans hk_le (NNReal.coe_le_coe.mpr hle_t)
      rw [hmin_eq, NNReal.dist_eq, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      rw [abs_of_nonpos (by linarith)]
      have h2n_ge : (n : ℝ) < (2 : ℝ) ^ n := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h1e : 1 / (2 : ℝ) ^ n < ε := by
        rw [div_lt_iff₀ h2pos]
        have hNle : 1 / ε < (2 : ℝ) ^ n := lt_trans hN (lt_of_le_of_lt (Nat.cast_le.mpr hn) h2n_ge)
        have := (div_lt_iff₀ hε).mp hNle
        linarith
      linarith
    · simp only [f, h, ↓reduceIte]; exact tendsto_const_nhds
  letI : MeasurableSpace Ω := filt W t
  exact measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hf_tend)

lemma measurableAfter_sample {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞}
    (hτ : StoppingAfter W q₄ τ) :
    MeasurableAfter W q₄ τ (fun ω => if τ ω = ⊤ then 0 else W (τ ω).toNNReal ω) := by
  intro t hq s hs
  have hm := measurable_sample_trunc_filt hcont hτ hq
  have heq : {ω | (if τ ω = ⊤ then 0 else W (τ ω).toNNReal ω) ∈ s} ∩ {ω | τ ω ≤ (t : ℝ≥0∞)} =
      ((fun ω => if τ ω ≤ (t : ℝ≥0∞) then W (τ ω).toNNReal ω else 0) ⁻¹' s) ∩
      {ω | τ ω ≤ (t : ℝ≥0∞)} := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
    by_cases h : τ ω ≤ (t : ℝ≥0∞)
    · have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
      simp [h, hne]
    · simp [h]
  rw [heq]
  exact (hs.preimage hm).inter (hτ t hq t le_rfl)

/-- `ℝ≥0∞`-valued hitting times (returning `⊤` when the hitting set is empty). -/
noncomputable def hitBelowTop (g : ℝ≥0 → ℝ) (τ : ℝ≥0∞) (lo : ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | τ ≤ s ∧ ∃ u : ℝ≥0, s = (u : ℝ≥0∞) ∧ g u ≤ lo}

noncomputable def hitAboveTop (g : ℝ≥0 → ℝ) (τ : ℝ≥0∞) (hi : ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | τ ≤ s ∧ ∃ u : ℝ≥0, s = (u : ℝ≥0∞) ∧ hi ≤ g u}

noncomputable def hitExitTop (g : ℝ≥0 → ℝ) (τ : ℝ≥0∞) (lo hi : ℝ) : ℝ≥0∞ :=
  min (hitBelowTop g τ lo) (hitAboveTop g τ hi)

lemma le_hitBelowTop (g : ℝ≥0 → ℝ) (τ : ℝ≥0∞) (lo : ℝ) : τ ≤ hitBelowTop g τ lo :=
  le_sInf fun _ hs => hs.1

lemma le_hitAboveTop (g : ℝ≥0 → ℝ) (τ : ℝ≥0∞) (hi : ℝ) : τ ≤ hitAboveTop g τ hi :=
  le_sInf fun _ hs => hs.1

lemma le_hitExitTop (g : ℝ≥0 → ℝ) (τ : ℝ≥0∞) (lo hi : ℝ) : τ ≤ hitExitTop g τ lo hi :=
  le_min (le_hitBelowTop g τ lo) (le_hitAboveTop g τ hi)

lemma hitBelowTop_le_iff {g : ℝ≥0 → ℝ} (hg : Continuous g) (τ : ℝ≥0∞) (lo : ℝ) (r : ℝ≥0) :
    hitBelowTop g τ lo ≤ (r : ℝ≥0∞) ↔
      τ ≤ (r : ℝ≥0∞) ∧
      ∀ n : ℕ,
        g τ.toNNReal < lo + 1 / ((n : ℝ) + 1) ∨
        g r < lo + 1 / ((n : ℝ) + 1) ∨
        ∃ q : {q : ℚ // (0 : ℚ) ≤ q ∧ Real.toNNReal q ≤ r},
          τ ≤ (Real.toNNReal q.1 : ℝ≥0∞) ∧ g (Real.toNNReal q.1) < lo + 1 / ((n : ℝ) + 1) := by
  constructor
  · intro hle
    have hτr : τ ≤ (r : ℝ≥0∞) := le_trans (le_hitBelowTop g τ lo) hle
    have hτ_ne : τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτr
    have hτ_le_r : τ.toNNReal ≤ r := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ_ne]; exact hτr
    refine ⟨hτr, fun n => ?_⟩
    -- Since sInf ≤ r, for any ε > 0 there exists u ∈ [τ.toNNReal, r + ε] with g u ≤ lo;
    -- actually show ∃ u ∈ Icc τ.toNNReal r, g u ≤ lo by closedness!
    have hex : ∃ u ∈ Icc τ.toNNReal r, g u ≤ lo := by
      have hne_m : ∀ m : ℕ, ∃ u : ℝ≥0, τ.toNNReal ≤ u ∧ u ≤ r + 1 / ((m : ℝ≥0) + 1) ∧ g u ≤ lo := by
        intro m
        have hlt : hitBelowTop g τ lo < ((r + 1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) :=
          lt_of_le_of_lt hle (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right r (by positivity)))
        obtain ⟨s, ⟨hτs, u, rfl, hgu⟩, hslt⟩ := sInf_lt_iff.mp hlt
        refine ⟨u, ?_, le_of_lt (ENNReal.coe_lt_coe.mp hslt), hgu⟩
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ_ne]; exact hτs
      choose u hu1 hu2 hgu using hne_m
      have hmem_K : ∀ m, u m ∈ Icc τ.toNNReal (r + 1) := fun m => by
        refine ⟨hu1 m, le_trans (hu2 m) (add_le_add_right ?_ r)⟩
        exact div_le_self zero_le (by norm_cast; omega)
      obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hmem_K
      have hu₀_le : u₀ ≤ r := by
        have htend_rhs : Tendsto (fun m => r + 1 / ((φ m : ℝ≥0) + 1)) atTop (𝓝 (r + 0)) := by
          refine tendsto_const_nhds.add ?_
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun m hm => ?_⟩
          rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (by positivity)]
          push_cast
          have hφm : N ≤ φ m := le_trans hm (hφ_mono.id_le m)
          have h1 : 1 / ε < (φ m : ℝ) + 1 := by
            have : (N : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr hφm
            linarith
          have hpos : (0 : ℝ) < (φ m : ℝ) + 1 := by positivity
          rw [div_lt_iff₀ hpos]; have := (div_lt_iff₀ hε).mp h1; linarith
        rw [add_zero] at htend_rhs
        exact le_of_tendsto_of_tendsto hφ_tend htend_rhs (Eventually.of_forall fun m => hu2 (φ m))
      have hgu₀ : g u₀ ≤ lo :=
        le_of_tendsto ((hg.tendsto u₀).comp hφ_tend) (Eventually.of_forall fun m => hgu (φ m))
      exact ⟨u₀, ⟨hu₀_mem.1, hu₀_le⟩, hgu₀⟩
    obtain ⟨u, hu, hgu⟩ := hex
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hlt_u : g u < lo + 1 / ((n : ℝ) + 1) := by linarith
    by_cases hu1 : u = τ.toNNReal
    · subst hu1; exact Or.inl hlt_u
    · by_cases hu2 : u = r
      · subst hu2; exact Or.inr (Or.inl hlt_u)
      · right; right
        have hlt1 : τ.toNNReal < u := lt_of_le_of_ne hu.1 (Ne.symm hu1)
        have hlt2 : u < r := lt_of_le_of_ne hu.2 hu2
        obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := u))
          (lo + 1 / ((n : ℝ) + 1) - g u) (by linarith)
        let lo_q : ℝ := max (τ.toNNReal : ℝ) ((u : ℝ) - δ / 2)
        let hi_q : ℝ := min (r : ℝ) ((u : ℝ) + δ / 2)
        have hlohi : lo_q < hi_q := by
          simp only [lo_q, hi_q, max_lt_iff, lt_min_iff]
          have h1 := NNReal.coe_lt_coe.mpr hlt1
          have h2 := NNReal.coe_lt_coe.mpr hlt2
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlohi
        have hq_r : (0 : ℝ) ≤ (q : ℝ) := le_trans τ.toNNReal.2 (le_trans (le_max_left _ _) (le_of_lt hq1))
        have hq_nn : (0 : ℚ) ≤ q := by exact_mod_cast hq_r
        have hq_ge : τ.toNNReal ≤ Real.toNNReal q := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
          exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1)
        have hq_le : Real.toNNReal q ≤ r := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
          exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
        have hdist : dist (Real.toNNReal q) u < δ := by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_r, abs_lt]
          constructor <;> linarith [le_max_right (τ.toNNReal : ℝ) ((u : ℝ) - δ / 2),
            min_le_right (r : ℝ) ((u : ℝ) + δ / 2)]
        have hgd : |g (Real.toNNReal q) - g u| < lo + 1 / ((n : ℝ) + 1) - g u := by
          simpa [Real.dist_eq] using hc hdist
        refine ⟨⟨q, hq_nn, hq_le⟩, ?_, by linarith [(abs_lt.mp hgd).2]⟩
        rw [← ENNReal.coe_toNNReal hτ_ne, ENNReal.coe_le_coe]; exact hq_ge
  · rintro ⟨hτr, hall⟩
    have hτ_ne : τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτr
    have hτ_le_r : τ.toNNReal ≤ r := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ_ne]; exact hτr
    have hseq : ∀ n : ℕ, ∃ u ∈ Icc τ.toNNReal r, g u < lo + 1 / ((n : ℝ) + 1) := by
      intro n
      rcases hall n with h1 | h2 | ⟨q, hq1, hq2⟩
      · exact ⟨τ.toNNReal, ⟨le_rfl, hτ_le_r⟩, h1⟩
      · exact ⟨r, ⟨hτ_le_r, le_rfl⟩, h2⟩
      · refine ⟨Real.toNNReal q.1, ⟨?_, q.2.2⟩, hq2⟩
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ_ne]; exact hq1
    choose u hu hgu using hseq
    obtain ⟨u₀, hu₀, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hu
    have hgu₀ : g u₀ ≤ lo := by
      have htend_rhs : Tendsto (fun n => lo + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (lo + 0)) := by
        refine tendsto_const_nhds.add ?_
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        have hpos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
        have h1 : 1 / ε < (φ n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (le_trans hn (hφ_mono.id_le n))
          linarith
        rw [div_lt_iff₀ hpos]; have := (div_lt_iff₀ hε).mp h1; linarith
      rw [add_zero] at htend_rhs
      exact le_of_tendsto_of_tendsto ((hg.tendsto u₀).comp hφ_tend) htend_rhs
        (Eventually.of_forall fun n => le_of_lt (hgu (φ n)))
    have hmem : (u₀ : ℝ≥0∞) ∈ {s : ℝ≥0∞ | τ ≤ s ∧ ∃ u : ℝ≥0, s = (u : ℝ≥0∞) ∧ g u ≤ lo} := by
      refine ⟨?_, u₀, rfl, hgu₀⟩
      rw [← ENNReal.coe_toNNReal hτ_ne, ENNReal.coe_le_coe]; exact hu₀.1
    exact le_trans (sInf_le hmem) (ENNReal.coe_le_coe.mpr hu₀.2)

lemma hitAboveTop_eq_hitBelowTop_neg (g : ℝ≥0 → ℝ) (τ : ℝ≥0∞) (hi : ℝ) :
    hitAboveTop g τ hi = hitBelowTop (-g) τ (-hi) := by
  unfold hitAboveTop hitBelowTop; congr 1; ext s; simp

lemma stoppingAfter_hitBelowTop {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞} {L : Ω → ℝ}
    (hτ : StoppingAfter W q₄ τ) (hL : MeasurableAfter W q₄ τ L) :
    StoppingAfter W q₄ (fun ω => hitBelowTop (fun s => W s ω) (τ ω) (L ω)) := by
  intro t hq r hrt
  have heq : {ω | hitBelowTop (fun s => W s ω) (τ ω) (L ω) ≤ (r : ℝ≥0∞)} =
      {ω | τ ω ≤ (r : ℝ≥0∞)} ∩
      ⋂ n : ℕ,
        ({ω | (if τ ω ≤ (t : ℝ≥0∞) then W (τ ω).toNNReal ω else 0) <
              (if τ ω ≤ (t : ℝ≥0∞) then L ω else 0) + 1 / ((n : ℝ) + 1)} ∪
         {ω | W r ω < (if τ ω ≤ (t : ℝ≥0∞) then L ω else 0) + 1 / ((n : ℝ) + 1)} ∪
         ⋃ q : {q : ℚ // (0 : ℚ) ≤ q ∧ Real.toNNReal q ≤ r},
           ({ω | τ ω ≤ (Real.toNNReal q.1 : ℝ≥0∞)} ∩
            {ω | W (Real.toNNReal q.1) ω <
                 (if τ ω ≤ (t : ℝ≥0∞) then L ω else 0) + 1 / ((n : ℝ) + 1)})) := by
    ext ω
    simp only [mem_ofPred_eq, hitBelowTop_le_iff (hcont ω), mem_inter_iff, mem_iInter,
      mem_union, mem_iUnion]
    constructor
    · rintro ⟨hτr, hall⟩
      have hτt : τ ω ≤ (t : ℝ≥0∞) := le_trans hτr (ENNReal.coe_le_coe.mpr hrt)
      refine ⟨hτr, fun n => ?_⟩
      simp only [hτt, ↓reduceIte]
      rcases hall n with h1 | h2 | ⟨q, hq1, hq2⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨q, hq1, hq2⟩
    · rintro ⟨hτr, hall⟩
      have hτt : τ ω ≤ (t : ℝ≥0∞) := le_trans hτr (ENNReal.coe_le_coe.mpr hrt)
      refine ⟨hτr, fun n => ?_⟩
      have hn := hall n
      simp only [hτt, ↓reduceIte] at hn
      rcases hn with (h1 | h2) | ⟨q, hq1, hq2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨q, hq1, hq2⟩)
  rw [heq]
  have hmWτ := measurable_sample_trunc_filt hcont hτ hq
  have hmL := measurable_real_of_measurableAfter hτ hL hq
  refine (hτ t hq r hrt).inter (MeasurableSet.iInter fun n => ?_)
  refine ((measurableSet_lt hmWτ (hmL.add measurable_const)).union
    (measurableSet_lt (measurable_filt_eval W hrt) (hmL.add measurable_const))).union ?_
  exact MeasurableSet.iUnion fun q =>
    (hτ t hq (Real.toNNReal q.1) (le_trans q.2.2 hrt)).inter
      (measurableSet_lt (measurable_filt_eval W (le_trans q.2.2 hrt)) (hmL.add measurable_const))

lemma stoppingAfter_hitAboveTop {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞} {L : Ω → ℝ}
    (hτ : StoppingAfter W q₄ τ) (hL : MeasurableAfter W q₄ τ L) :
    StoppingAfter W q₄ (fun ω => hitAboveTop (fun s => W s ω) (τ ω) (L ω)) := by
  have heq : (fun ω => hitAboveTop (fun s => W s ω) (τ ω) (L ω)) =
      fun ω => hitBelowTop (fun s => -W s ω) (τ ω) (-L ω) := by
    ext ω; exact hitAboveTop_eq_hitBelowTop_neg (fun s => W s ω) (τ ω) (L ω)
  rw [heq]
  have hfilt_neg : ∀ t : ℝ≥0, filt (fun s ω => -W s ω) t = filt W t := by
    intro t
    unfold filt
    apply le_antisymm
    · refine iSup_le fun s => ?_
      rw [MeasurableSpace.comap_le_iff_le_map]
      exact measurable_neg.comp (measurable_filt_eval W s.2)
    · refine iSup_le fun s => ?_
      rw [MeasurableSpace.comap_le_iff_le_map]
      have hm : Measurable[filt (fun u ω => -W u ω) t] (fun ω => W s.1 ω) := by
        convert measurable_neg.comp (measurable_filt_eval (fun u ω => -W u ω) s.2) using 1
        ext ω; simp
      exact hm
  have hτ' : StoppingAfter (fun s ω => -W s ω) q₄ τ := fun t hq r hrt => by
    rw [hfilt_neg t]; exact hτ t hq r hrt
  have hL' : MeasurableAfter (fun s ω => -W s ω) q₄ τ (fun ω => -L ω) := fun t hq s hs => by
    rw [hfilt_neg t]
    exact hL t hq (Neg.neg ⁻¹' s) (hs.preimage measurable_neg)
  intro t hq r hrt
  rw [← hfilt_neg t]
  exact stoppingAfter_hitBelowTop (fun ω => (hcont ω).neg) hτ' hL' t hq r hrt

lemma stoppingAfter_hitExitTop {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞} {lo hi : Ω → ℝ}
    (hτ : StoppingAfter W q₄ τ) (hlo : MeasurableAfter W q₄ τ lo)
    (hhi : MeasurableAfter W q₄ τ hi) :
    StoppingAfter W q₄ (fun ω => hitExitTop (fun s => W s ω) (τ ω) (lo ω) (hi ω)) := by
  intro t hq r hrt
  have heq : {ω | hitExitTop (fun s => W s ω) (τ ω) (lo ω) (hi ω) ≤ (r : ℝ≥0∞)} =
      {ω | hitBelowTop (fun s => W s ω) (τ ω) (lo ω) ≤ (r : ℝ≥0∞)} ∪
      {ω | hitAboveTop (fun s => W s ω) (τ ω) (hi ω) ≤ (r : ℝ≥0∞)} := by
    ext ω; simp [hitExitTop, min_le_iff]
  rw [heq]
  exact (stoppingAfter_hitBelowTop hcont hτ hlo t hq r hrt).union
    (stoppingAfter_hitAboveTop hcont hτ hhi t hq r hrt)

noncomputable def sSupTop (g : ℝ≥0 → ℝ) (T S : ℝ≥0∞) : ℝ :=
  if S = ⊤ then 0 else sSup (g '' Icc T.toNNReal S.toNNReal)

noncomputable def sInfTop (g : ℝ≥0 → ℝ) (T S : ℝ≥0∞) : ℝ :=
  if S = ⊤ then 0 else sInf (g '' Icc T.toNNReal S.toNNReal)

lemma measurableAfter_sSupTop {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) {q₄ : ℝ≥0} {T S : Ω → ℝ≥0∞}
    (hT : StoppingAfter W q₄ T) (hS : StoppingAfter W q₄ S) (hTS : ∀ ω, T ω ≤ S ω) :
    MeasurableAfter W q₄ S (fun ω => sSupTop (fun s => W s ω) (T ω) (S ω)) := by
  intro t hq
  -- Show f ω := if S ω ≤ t then sSupTop ... else 0 is filt W t-measurable!
  let f : Ω → ℝ := fun ω => if S ω ≤ (t : ℝ≥0∞) then sSupTop (fun s => W s ω) (T ω) (S ω) else 0
  have hf_meas : Measurable[filt W t] f := by
    letI : MeasurableSpace Ω := filt W t
    refine measurable_of_Iic fun y => ?_
    have hmWT := measurable_sample_trunc_filt hcont hT hq
    have hmWS := measurable_sample_trunc_filt hcont hS hq
    have heq : f ⁻¹' Iic y =
        ({ω | S ω ≤ (t : ℝ≥0∞)} ∩
          {ω | (if T ω ≤ (t : ℝ≥0∞) then W (T ω).toNNReal ω else 0) ≤ y} ∩
          {ω | (if S ω ≤ (t : ℝ≥0∞) then W (S ω).toNNReal ω else 0) ≤ y} ∩
          ⋂ q : {q : ℚ // (0 : ℚ) ≤ q ∧ Real.toNNReal q ≤ t},
            ({ω | T ω ≤ (Real.toNNReal q.1 : ℝ≥0∞)}ᶜ ∪
             {ω | S ω < (Real.toNNReal q.1 : ℝ≥0∞)} ∪
             {ω | W (Real.toNNReal q.1) ω ≤ y})) ∪
        (if (0 : ℝ) ≤ y then {ω | S ω ≤ (t : ℝ≥0∞)}ᶜ else ∅) := by
      ext ω
      simp only [f, mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_iInter, mem_compl_iff]
      by_cases hSt : S ω ≤ (t : ℝ≥0∞)
      · have hTt : T ω ≤ (t : ℝ≥0∞) := le_trans (hTS ω) hSt
        have hS_ne : S ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hSt
        have hT_ne : T ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hTt
        have hTS_nn : (T ω).toNNReal ≤ (S ω).toNNReal := by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hT_ne, ENNReal.coe_toNNReal hS_ne]
          exact hTS ω
        simp only [hSt, hTt, hS_ne, ↓reduceIte, sSupTop, true_and]
        have hright : (ω ∈ if (0 : ℝ) ≤ y then {ω | S ω ≤ (t : ℝ≥0∞)}ᶜ else ∅) ↔ False := by
          split_ifs <;> simp [hSt]
        rw [hright, or_false]
        constructor
        · intro hsup
          have hbdd : BddAbove ((fun s => W s ω) '' Icc (T ω).toNNReal (S ω).toNNReal) :=
            (isCompact_Icc.image (hcont ω)).bddAbove
          refine ⟨⟨le_trans (le_csSup hbdd ⟨(T ω).toNNReal, ⟨le_rfl, hTS_nn⟩, rfl⟩) hsup,
                   le_trans (le_csSup hbdd ⟨(S ω).toNNReal, ⟨hTS_nn, le_rfl⟩, rfl⟩) hsup⟩,
                  fun q => ?_⟩
          by_cases h1 : T ω ≤ (Real.toNNReal q.1 : ℝ≥0∞)
          · by_cases h2 : S ω < (Real.toNNReal q.1 : ℝ≥0∞)
            · exact Or.inl (Or.inr h2)
            · right
              have hq_ge : (T ω).toNNReal ≤ Real.toNNReal q.1 := by
                rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hT_ne]; exact h1
              have hq_le : Real.toNNReal q.1 ≤ (S ω).toNNReal := by
                rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hS_ne]; exact not_lt.mp h2
              exact le_trans (le_csSup hbdd ⟨Real.toNNReal q.1, ⟨hq_ge, hq_le⟩, rfl⟩) hsup
          · exact Or.inl (Or.inl h1)
        · rintro ⟨⟨hWT, hWS⟩, hq⟩
          refine csSup_le ⟨W (T ω).toNNReal ω, (T ω).toNNReal, ⟨le_rfl, hTS_nn⟩, rfl⟩ ?_
          rintro _ ⟨s, hs, rfl⟩
          by_cases hs1 : s = (T ω).toNNReal
          · subst hs1; exact hWT
          · by_cases hs2 : s = (S ω).toNNReal
            · subst hs2; exact hWS
            · have hlt1 : (T ω).toNNReal < s := lt_of_le_of_ne hs.1 (Ne.symm hs1)
              have hlt2 : s < (S ω).toNNReal := lt_of_le_of_ne hs.2 hs2
              refine le_of_forall_pos_le_add fun ε hε => ?_
              obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp ((hcont ω).continuousAt (x := s)) ε hε
              let lo : ℝ := max ((T ω).toNNReal : ℝ) ((s : ℝ) - δ / 2)
              let hi : ℝ := min ((S ω).toNNReal : ℝ) ((s : ℝ) + δ / 2)
              have hlohi : lo < hi := by
                simp only [lo, hi, max_lt_iff, lt_min_iff]
                have h1 := NNReal.coe_lt_coe.mpr hlt1
                have h2 := NNReal.coe_lt_coe.mpr hlt2
                exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
              obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlohi
              have hq_r : (0 : ℝ) ≤ (q : ℝ) :=
                le_trans (T ω).toNNReal.2 (le_trans (le_max_left _ _) (le_of_lt hqlo))
              have hq_nn : (0 : ℚ) ≤ q := by exact_mod_cast hq_r
              have hq_ge : (T ω).toNNReal ≤ Real.toNNReal q := by
                rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
                exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hqlo)
              have hq_leS : Real.toNNReal q ≤ (S ω).toNNReal := by
                rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
                exact le_of_lt (lt_of_lt_of_le hqhi (min_le_left _ _))
              have hq_let : Real.toNNReal q ≤ t := le_trans hq_leS (by
                rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hS_ne]; exact hSt)
              have hq_cond := hq ⟨q, hq_nn, hq_let⟩
              have hTq : T ω ≤ (Real.toNNReal q : ℝ≥0∞) := by
                rw [← ENNReal.coe_toNNReal hT_ne, ENNReal.coe_le_coe]; exact hq_ge
              have hnotSq : ¬ S ω < (Real.toNNReal q : ℝ≥0∞) := not_lt.mpr (by
                rw [← ENNReal.coe_toNNReal hS_ne, ENNReal.coe_le_coe]; exact hq_leS)
              have hWq : W (Real.toNNReal q) ω ≤ y := by
                rcases hq_cond with (h1 | h2) | h3
                · exact absurd hTq h1
                · exact absurd h2 hnotSq
                · exact h3
              have hdist : dist (Real.toNNReal q) s < δ := by
                rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_r, abs_lt]
                constructor <;> linarith [le_max_right ((T ω).toNNReal : ℝ) ((s : ℝ) - δ / 2),
                  min_le_right ((S ω).toNNReal : ℝ) ((s : ℝ) + δ / 2)]
              have hgd : |W (Real.toNNReal q) ω - W s ω| < ε := by
                simpa [Real.dist_eq] using hc hdist
              linarith [(abs_lt.mp hgd).1]
      · simp only [hSt, ↓reduceIte, false_and, false_or]
        split_ifs with h0 <;> simp [hSt, h0]
    rw [heq]
    refine (((hS t hq t le_rfl).inter (measurableSet_le hmWT measurable_const)).inter
      (measurableSet_le hmWS measurable_const) |>.inter (MeasurableSet.iInter fun q => ?_)).union ?_
    · exact ((hT t hq (Real.toNNReal q.1) q.2.2).compl.union
        (stoppingAfter_lt hS hq q.2.2)).union
        (measurableSet_le (measurable_filt_eval W q.2.2) measurable_const)
    · split_ifs
      · exact (hS t hq t le_rfl).compl
      · exact MeasurableSet.empty
  intro s hs
  have heq : {ω | sSupTop (fun u => W u ω) (T ω) (S ω) ∈ s} ∩ {ω | S ω ≤ (t : ℝ≥0∞)} =
      (f ⁻¹' s) ∩ {ω | S ω ≤ (t : ℝ≥0∞)} := by
    ext ω; simp only [f, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    by_cases h : S ω ≤ (t : ℝ≥0∞) <;> simp [h]
  rw [heq]
  exact (hs.preimage hf_meas).inter (hS t hq t le_rfl)

lemma measurableAfter_sInfTop {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) {q₄ : ℝ≥0} {T S : Ω → ℝ≥0∞}
    (hT : StoppingAfter W q₄ T) (hS : StoppingAfter W q₄ S) (hTS : ∀ ω, T ω ≤ S ω) :
    MeasurableAfter W q₄ S (fun ω => sInfTop (fun s => W s ω) (T ω) (S ω)) := by
  have heq : (fun ω => sInfTop (fun s => W s ω) (T ω) (S ω)) =
      fun ω => -sSupTop (fun s => -W s ω) (T ω) (S ω) := by
    ext ω
    unfold sInfTop sSupTop
    split_ifs with h
    · simp
    · have himg : (fun s => -W s ω) '' Icc (T ω).toNNReal (S ω).toNNReal =
          -((fun s => W s ω) '' Icc (T ω).toNNReal (S ω).toNNReal) := by
        ext y; simp only [mem_image, Set.mem_neg]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
        · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by linarith⟩
      rw [himg, Real.sSup_neg, neg_neg]
  rw [heq]
  have hfilt_neg : ∀ t : ℝ≥0, filt (fun s ω => -W s ω) t = filt W t := by
    intro t; unfold filt
    apply le_antisymm
    · refine iSup_le fun s => ?_
      rw [MeasurableSpace.comap_le_iff_le_map]
      exact measurable_neg.comp (measurable_filt_eval W s.2)
    · refine iSup_le fun s => ?_
      rw [MeasurableSpace.comap_le_iff_le_map]
      have hm : Measurable[filt (fun u ω => -W u ω) t] (fun ω => W s.1 ω) := by
        convert measurable_neg.comp (measurable_filt_eval (fun u ω => -W u ω) s.2) using 1
        ext ω; simp
      exact hm
  have hT' : StoppingAfter (fun s ω => -W s ω) q₄ T := fun t hq r hrt => by
    rw [hfilt_neg t]; exact hT t hq r hrt
  have hS' : StoppingAfter (fun s ω => -W s ω) q₄ S := fun t hq r hrt => by
    rw [hfilt_neg t]; exact hS t hq r hrt
  have hsup := measurableAfter_sSupTop (fun ω => (hcont ω).neg) hT' hS' hTS
  intro t hq s hs
  rw [← hfilt_neg t]
  exact hsup t hq (Neg.neg ⁻¹' s) (hs.preimage measurable_neg)

/-- `ℝ≥0∞`-valued canonical excursion state matching `RecState` on every `GoodPath`. -/
structure RecStateTop where
  b : ℝ≥0∞
  m : ℝ
  M : ℝ
  τ : ℝ≥0∞
  bit : Bool

noncomputable def initStateTop (g : ℝ≥0 → ℝ) (a₀ b₀ : ℝ≥0) : RecStateTop :=
  let m₀ := sInf (g '' Icc a₀ b₀)
  let M₀ := sSup (g '' Icc a₀ b₀)
  let τ₀ := hitExitTop g (b₀ : ℝ≥0∞) m₀ M₀
  ⟨(b₀ : ℝ≥0∞), m₀, M₀, τ₀, if τ₀ = ⊤ then false else decide (M₀ ≤ g τ₀.toNNReal)⟩

noncomputable def nextStateTop (g : ℝ≥0 → ℝ) (st : RecStateTop) : RecStateTop :=
  if st.bit then
    let σ := hitBelowTop g st.τ st.m
    let M' := sSupTop g st.τ σ
    let b' := hitAboveTop g σ st.M
    let m' := sInfTop g σ b'
    let τ' := hitExitTop g b' m' M'
    ⟨b', m', M', τ', if τ' = ⊤ then false else decide (M' ≤ g τ'.toNNReal)⟩
  else
    let σ := hitAboveTop g st.τ st.M
    let m' := sInfTop g st.τ σ
    let b' := hitBelowTop g σ st.m
    let M' := sSupTop g σ b'
    let τ' := hitExitTop g b' m' M'
    ⟨b', m', M', τ', if τ' = ⊤ then false else decide (M' ≤ g τ'.toNNReal)⟩

noncomputable def recSeqTop (g : ℝ≥0 → ℝ) (a₀ b₀ : ℝ≥0) : ℕ → RecStateTop
  | 0 => initStateTop g a₀ b₀
  | k + 1 => nextStateTop g (recSeqTop g a₀ b₀ k)

lemma recSeqTop_tau_mono (g : ℝ≥0 → ℝ) (a₀ b₀ : ℝ≥0) :
    Monotone (fun k => (recSeqTop g a₀ b₀ k).τ) := by
  refine monotone_nat_of_le_succ fun k => ?_
  dsimp [recSeqTop, nextStateTop]
  by_cases hbit : (recSeqTop g a₀ b₀ k).bit = true
  · simp only [hbit, ↓reduceIte]
    exact le_trans (le_hitBelowTop _ _ _) (le_trans (le_hitAboveTop _ _ _) (le_hitExitTop _ _ _ _))
  · have hbf : (recSeqTop g a₀ b₀ k).bit = false := Bool.eq_false_iff.mpr hbit
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact le_trans (le_hitAboveTop _ _ _) (le_trans (le_hitBelowTop _ _ _) (le_hitExitTop _ _ _ _))

/-- Helper: branching on a `MeasurableAfter`-measurable `Bool` preserves `StoppingAfter` and `MeasurableAfter`. -/
lemma stoppingAfter_ite {Ω : Type} {W : ℝ≥0 → Ω → ℝ} {q₄ : ℝ≥0} {τ τ₁ τ₂ : Ω → ℝ≥0∞}
    {B : Ω → Bool} (hτ : StoppingAfter W q₄ τ) (hB : MeasurableAfter W q₄ τ B)
    (hτ₁ : StoppingAfter W q₄ τ₁) (hτ₂ : StoppingAfter W q₄ τ₂)
    (hle₁ : ∀ ω, τ ω ≤ τ₁ ω) (hle₂ : ∀ ω, τ ω ≤ τ₂ ω) :
    StoppingAfter W q₄ (fun ω => if B ω then τ₁ ω else τ₂ ω) := by
  intro t hq r hrt
  have heq : {ω | (if B ω then τ₁ ω else τ₂ ω) ≤ (r : ℝ≥0∞)} =
      (({ω | B ω = true} ∩ {ω | τ ω ≤ (t : ℝ≥0∞)}) ∩ {ω | τ₁ ω ≤ (r : ℝ≥0∞)}) ∪
      (({ω | B ω = false} ∩ {ω | τ ω ≤ (t : ℝ≥0∞)}) ∩ {ω | τ₂ ω ≤ (r : ℝ≥0∞)}) := by
    ext ω; simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
    cases hBω : B ω <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, false_or, true_and, or_false]
    · constructor
      · intro h; exact ⟨le_trans (hle₂ ω) (le_trans h (ENNReal.coe_le_coe.mpr hrt)), h⟩
      · exact And.right
    · constructor
      · intro h; exact ⟨le_trans (hle₁ ω) (le_trans h (ENNReal.coe_le_coe.mpr hrt)), h⟩
      · exact And.right
  rw [heq]
  exact ((hB t hq {true} trivial).inter (hτ₁ t hq r hrt)).union
    ((hB t hq {false} trivial).inter (hτ₂ t hq r hrt))

lemma measurableAfter_ite {Ω : Type} {α : Type*} [MeasurableSpace α]
    {W : ℝ≥0 → Ω → ℝ} {q₄ : ℝ≥0} {τ τ₁ τ₂ : Ω → ℝ≥0∞} {B : Ω → Bool} {X₁ X₂ : Ω → α}
    (hτ : StoppingAfter W q₄ τ) (hB : MeasurableAfter W q₄ τ B)
    (hτ₁ : StoppingAfter W q₄ τ₁) (hτ₂ : StoppingAfter W q₄ τ₂)
    (hle₁ : ∀ ω, τ ω ≤ τ₁ ω) (hle₂ : ∀ ω, τ ω ≤ τ₂ ω)
    (hX₁ : MeasurableAfter W q₄ τ₁ X₁) (hX₂ : MeasurableAfter W q₄ τ₂ X₂) :
    MeasurableAfter W q₄ (fun ω => if B ω then τ₁ ω else τ₂ ω)
      (fun ω => if B ω then X₁ ω else X₂ ω) := by
  intro t hq s hs
  have heq : {ω | (if B ω then X₁ ω else X₂ ω) ∈ s} ∩
      {ω | (if B ω then τ₁ ω else τ₂ ω) ≤ (t : ℝ≥0∞)} =
      (({ω | B ω = true} ∩ {ω | τ ω ≤ (t : ℝ≥0∞)}) ∩ ({ω | X₁ ω ∈ s} ∩ {ω | τ₁ ω ≤ (t : ℝ≥0∞)})) ∪
      (({ω | B ω = false} ∩ {ω | τ ω ≤ (t : ℝ≥0∞)}) ∩ ({ω | X₂ ω ∈ s} ∩ {ω | τ₂ ω ≤ (t : ℝ≥0∞)})) := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_union]
    cases hBω : B ω <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, false_or, true_and, or_false]
    · constructor
      · rintro ⟨h1, h2⟩; exact ⟨le_trans (hle₂ ω) h2, h1, h2⟩
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · constructor
      · rintro ⟨h1, h2⟩; exact ⟨le_trans (hle₁ ω) h2, h1, h2⟩
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  rw [heq]
  exact ((hB t hq {true} trivial).inter (hX₁ t hq s hs)).union
    ((hB t hq {false} trivial).inter (hX₂ t hq s hs))

lemma measurableAfter_decide_le {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) {q₄ : ℝ≥0} {τ : Ω → ℝ≥0∞} {M : Ω → ℝ}
    (hτ : StoppingAfter W q₄ τ) (hM : MeasurableAfter W q₄ τ M) :
    MeasurableAfter W q₄ τ
      (fun ω => if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) := by
  classical
  intro t hq s _
  letI : MeasurableSpace Ω := filt W t
  have hmW := measurable_sample_trunc_filt hcont hτ hq
  have hmM := measurable_real_of_measurableAfter hτ hM hq
  have htrue : MeasurableSet[filt W t]
      ({ω | (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) = true} ∩
       {ω | τ ω ≤ (t : ℝ≥0∞)}) := by
    have heq : {ω | (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) = true} ∩
        {ω | τ ω ≤ (t : ℝ≥0∞)} =
        {ω | (if τ ω ≤ (t : ℝ≥0∞) then M ω else 0) ≤
             (if τ ω ≤ (t : ℝ≥0∞) then W (τ ω).toNNReal ω else 0)} ∩
        {ω | τ ω ≤ (t : ℝ≥0∞)} := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq]
      by_cases h : τ ω ≤ (t : ℝ≥0∞)
      · have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
        simp [h, hne]
      · simp [h]
    rw [heq]; exact (measurableSet_le hmM hmW).inter (hτ t hq t le_rfl)
  have hfalse : MeasurableSet[filt W t]
      ({ω | (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) = false} ∩
       {ω | τ ω ≤ (t : ℝ≥0∞)}) := by
    have heq : {ω | (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) = false} ∩
        {ω | τ ω ≤ (t : ℝ≥0∞)} =
        {ω | τ ω ≤ (t : ℝ≥0∞)} \
        ({ω | (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) = true} ∩
         {ω | τ ω ≤ (t : ℝ≥0∞)}) := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_diff]
      cases (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) <;> simp
    rw [heq]; exact (hτ t hq t le_rfl).diff htrue
  have hdecomp : {ω | (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) ∈ s} ∩
      {ω | τ ω ≤ (t : ℝ≥0∞)} =
      (if true ∈ s then
        {ω | (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) = true} ∩
        {ω | τ ω ≤ (t : ℝ≥0∞)} else ∅) ∪
      (if false ∈ s then
        {ω | (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) = false} ∩
        {ω | τ ω ≤ (t : ℝ≥0∞)} else ∅) := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_union]
    by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;>
      simp only [h1, h2, ↓reduceIte, mem_empty_iff_false, or_false, false_or, mem_inter_iff, mem_ofPred_eq]
    · cases h : (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) <;> simp [h1, h2]
    · cases h : (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) <;> simp [h1, h2]
    · cases h : (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) <;> simp [h1, h2]
    · cases h : (if τ ω = ⊤ then false else decide (M ω ≤ W (τ ω).toNNReal ω)) <;> simp [h1, h2]
  rw [hdecomp]
  refine MeasurableSet.union ?_ ?_
  · split_ifs; exact htrue; exact MeasurableSet.empty
  · split_ifs; exact hfalse; exact MeasurableSet.empty

/-- All components of `recSeqTop (W · ω) (a₀ ω) (b₀ ω) k` are adapted after `q₄` whenever
`a₀, b₀` are `filt W q₄`-measurable with `a₀ ≤ b₀ ≤ q₄`. -/
lemma recSeqTop_adapted {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) {q₄ : ℝ≥0} {a₀ b₀ : Ω → ℝ≥0}
    (ha₀ : Measurable[filt W q₄] a₀) (hb₀ : Measurable[filt W q₄] b₀)
    (hab : ∀ ω, a₀ ω ≤ b₀ ω) (hbq : ∀ ω, b₀ ω ≤ q₄) :
    ∀ k : ℕ,
      let st := fun ω => recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) k
      StoppingAfter W q₄ (fun ω => (st ω).τ) ∧
      MeasurableAfter W q₄ (fun ω => (st ω).τ) (fun ω => (st ω).m) ∧
      MeasurableAfter W q₄ (fun ω => (st ω).τ) (fun ω => (st ω).M) ∧
      MeasurableAfter W q₄ (fun ω => (st ω).τ) (fun ω => (st ω).bit) := by
  intro k
  induction k with
  | zero =>
    have ha_stop : StoppingAfter W q₄ (fun ω => (a₀ ω : ℝ≥0∞)) := stoppingAfter_of_filt ha₀
    have hb_stop : StoppingAfter W q₄ (fun ω => (b₀ ω : ℝ≥0∞)) := stoppingAfter_of_filt hb₀
    have hab_top : ∀ ω, (a₀ ω : ℝ≥0∞) ≤ (b₀ ω : ℝ≥0∞) := fun ω => ENNReal.coe_le_coe.mpr (hab ω)
    have hm₀_eq : (fun ω => sInf ((fun s => W s ω) '' Icc (a₀ ω) (b₀ ω))) =
        fun ω => sInfTop (fun s => W s ω) (a₀ ω : ℝ≥0∞) (b₀ ω : ℝ≥0∞) := by
      ext ω; simp [sInfTop]
    have hM₀_eq : (fun ω => sSup ((fun s => W s ω) '' Icc (a₀ ω) (b₀ ω))) =
        fun ω => sSupTop (fun s => W s ω) (a₀ ω : ℝ≥0∞) (b₀ ω : ℝ≥0∞) := by
      ext ω; simp [sSupTop]
    have hm₀_b : MeasurableAfter W q₄ (fun ω => (b₀ ω : ℝ≥0∞))
        (fun ω => sInf ((fun s => W s ω) '' Icc (a₀ ω) (b₀ ω))) := by
      rw [hm₀_eq]; exact measurableAfter_sInfTop hcont ha_stop hb_stop hab_top
    have hM₀_b : MeasurableAfter W q₄ (fun ω => (b₀ ω : ℝ≥0∞))
        (fun ω => sSup ((fun s => W s ω) '' Icc (a₀ ω) (b₀ ω))) := by
      rw [hM₀_eq]; exact measurableAfter_sSupTop hcont ha_stop hb_stop hab_top
    have hτ₀ : StoppingAfter W q₄ (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) 0).τ) :=
      stoppingAfter_hitExitTop hcont hb_stop hm₀_b hM₀_b
    have hle₀ : ∀ ω, (b₀ ω : ℝ≥0∞) ≤ (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) 0).τ := fun ω =>
      le_hitExitTop _ _ _ _
    have hm₀ := measurableAfter_mono hτ₀ hle₀ hm₀_b
    have hM₀ := measurableAfter_mono hτ₀ hle₀ hM₀_b
    have hbit₀ := measurableAfter_decide_le hcont hτ₀ hM₀
    exact ⟨hτ₀, hm₀, hM₀, hbit₀⟩
  | succ k ih =>
    rcases ih with ⟨hτ, hm, hM, hbit⟩
    set st := fun ω => recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) k
    -- True branch
    let σ₁ := fun ω => hitBelowTop (fun s => W s ω) (st ω).τ (st ω).m
    let M₁ := fun ω => sSupTop (fun s => W s ω) (st ω).τ (σ₁ ω)
    let b₁ := fun ω => hitAboveTop (fun s => W s ω) (σ₁ ω) (st ω).M
    let m₁ := fun ω => sInfTop (fun s => W s ω) (σ₁ ω) (b₁ ω)
    let τ₁ := fun ω => hitExitTop (fun s => W s ω) (b₁ ω) (m₁ ω) (M₁ ω)
    have hσ₁ : StoppingAfter W q₄ σ₁ := stoppingAfter_hitBelowTop hcont hτ hm
    have hle_τ_σ₁ : ∀ ω, (st ω).τ ≤ σ₁ ω := fun ω => le_hitBelowTop _ _ _
    have hM₁_σ : MeasurableAfter W q₄ σ₁ M₁ := measurableAfter_sSupTop hcont hτ hσ₁ hle_τ_σ₁
    have hM_σ₁ : MeasurableAfter W q₄ σ₁ (fun ω => (st ω).M) := measurableAfter_mono hσ₁ hle_τ_σ₁ hM
    have hb₁ : StoppingAfter W q₄ b₁ := stoppingAfter_hitAboveTop hcont hσ₁ hM_σ₁
    have hle_σ₁_b₁ : ∀ ω, σ₁ ω ≤ b₁ ω := fun ω => le_hitAboveTop _ _ _
    have hm₁_b : MeasurableAfter W q₄ b₁ m₁ := measurableAfter_sInfTop hcont hσ₁ hb₁ hle_σ₁_b₁
    have hM₁_b : MeasurableAfter W q₄ b₁ M₁ := measurableAfter_mono hb₁ hle_σ₁_b₁ hM₁_σ
    have hτ₁ : StoppingAfter W q₄ τ₁ := stoppingAfter_hitExitTop hcont hb₁ hm₁_b hM₁_b
    have hle_b₁_τ₁ : ∀ ω, b₁ ω ≤ τ₁ ω := fun ω => le_hitExitTop _ _ _ _
    have hle_τ_τ₁ : ∀ ω, (st ω).τ ≤ τ₁ ω := fun ω => le_trans (hle_τ_σ₁ ω) (le_trans (hle_σ₁_b₁ ω) (hle_b₁_τ₁ ω))
    have hm₁ := measurableAfter_mono hτ₁ hle_b₁_τ₁ hm₁_b
    have hM₁ := measurableAfter_mono hτ₁ hle_b₁_τ₁ hM₁_b
    -- False branch
    let σ₂ := fun ω => hitAboveTop (fun s => W s ω) (st ω).τ (st ω).M
    let m₂ := fun ω => sInfTop (fun s => W s ω) (st ω).τ (σ₂ ω)
    let b₂ := fun ω => hitBelowTop (fun s => W s ω) (σ₂ ω) (st ω).m
    let M₂ := fun ω => sSupTop (fun s => W s ω) (σ₂ ω) (b₂ ω)
    let τ₂ := fun ω => hitExitTop (fun s => W s ω) (b₂ ω) (m₂ ω) (M₂ ω)
    have hσ₂ : StoppingAfter W q₄ σ₂ := stoppingAfter_hitAboveTop hcont hτ hM
    have hle_τ_σ₂ : ∀ ω, (st ω).τ ≤ σ₂ ω := fun ω => le_hitAboveTop _ _ _
    have hm₂_σ : MeasurableAfter W q₄ σ₂ m₂ := measurableAfter_sInfTop hcont hτ hσ₂ hle_τ_σ₂
    have hm_σ₂ : MeasurableAfter W q₄ σ₂ (fun ω => (st ω).m) := measurableAfter_mono hσ₂ hle_τ_σ₂ hm
    have hb₂ : StoppingAfter W q₄ b₂ := stoppingAfter_hitBelowTop hcont hσ₂ hm_σ₂
    have hle_σ₂_b₂ : ∀ ω, σ₂ ω ≤ b₂ ω := fun ω => le_hitBelowTop _ _ _
    have hM₂_b : MeasurableAfter W q₄ b₂ M₂ := measurableAfter_sSupTop hcont hσ₂ hb₂ hle_σ₂_b₂
    have hm₂_b : MeasurableAfter W q₄ b₂ m₂ := measurableAfter_mono hb₂ hle_σ₂_b₂ hm₂_σ
    have hτ₂ : StoppingAfter W q₄ τ₂ := stoppingAfter_hitExitTop hcont hb₂ hm₂_b hM₂_b
    have hle_b₂_τ₂ : ∀ ω, b₂ ω ≤ τ₂ ω := fun ω => le_hitExitTop _ _ _ _
    have hle_τ_τ₂ : ∀ ω, (st ω).τ ≤ τ₂ ω := fun ω => le_trans (hle_τ_σ₂ ω) (le_trans (hle_σ₂_b₂ ω) (hle_b₂_τ₂ ω))
    have hm₂ := measurableAfter_mono hτ₂ hle_b₂_τ₂ hm₂_b
    have hM₂ := measurableAfter_mono hτ₂ hle_b₂_τ₂ hM₂_b
    -- Combine via `ite`
    have hτ' : StoppingAfter W q₄ (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).τ) := by
      have : (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).τ) =
          fun ω => if (st ω).bit then τ₁ ω else τ₂ ω := by
        ext ω; dsimp [recSeqTop, nextStateTop, st, τ₁, τ₂]; split_ifs <;> rfl
      rw [this]
      exact stoppingAfter_ite hτ hbit hτ₁ hτ₂ hle_τ_τ₁ hle_τ_τ₂
    have hm' : MeasurableAfter W q₄ (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).τ)
        (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).m) := by
      have h1 : (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).τ) =
          fun ω => if (st ω).bit then τ₁ ω else τ₂ ω := by
        ext ω; dsimp [recSeqTop, nextStateTop, st, τ₁, τ₂]; split_ifs <;> rfl
      have h2 : (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).m) =
          fun ω => if (st ω).bit then m₁ ω else m₂ ω := by
        ext ω; dsimp [recSeqTop, nextStateTop, st, m₁, m₂]; split_ifs <;> rfl
      rw [h1, h2]
      exact measurableAfter_ite hτ hbit hτ₁ hτ₂ hle_τ_τ₁ hle_τ_τ₂ hm₁ hm₂
    have hM' : MeasurableAfter W q₄ (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).τ)
        (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).M) := by
      have h1 : (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).τ) =
          fun ω => if (st ω).bit then τ₁ ω else τ₂ ω := by
        ext ω; dsimp [recSeqTop, nextStateTop, st, τ₁, τ₂]; split_ifs <;> rfl
      have h2 : (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).M) =
          fun ω => if (st ω).bit then M₁ ω else M₂ ω := by
        ext ω; dsimp [recSeqTop, nextStateTop, st, M₁, M₂]; split_ifs <;> rfl
      rw [h1, h2]
      exact measurableAfter_ite hτ hbit hτ₁ hτ₂ hle_τ_τ₁ hle_τ_τ₂ hM₁ hM₂
    have hbit' : MeasurableAfter W q₄ (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).τ)
        (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).bit) := by
      have h2 : (fun ω => (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).bit) =
          fun ω => if (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).τ = ⊤ then false
            else decide ((recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).M ≤
              W (recSeqTop (fun s => W s ω) (a₀ ω) (b₀ ω) (k + 1)).τ.toNNReal ω) := by
        ext ω; dsimp [recSeqTop, nextStateTop]; split_ifs <;> rfl
      rw [h2]
      exact measurableAfter_decide_le hcont hτ' hM'
    exact ⟨hτ', hm', hM', hbit'⟩

/-- On any `GoodPath`, `hitBelowTop`, `hitAboveTop`, `hitExitTop` agree with their finite counterparts. -/
lemma hitBelowTop_eq_coe {g : ℝ≥0 → ℝ} (hg : GoodPath g) (t : ℝ≥0) (lo : ℝ) :
    hitBelowTop g (t : ℝ≥0∞) lo = (hitBelow g t lo : ℝ≥0∞) := by
  have hne : {s : ℝ≥0 | t ≤ s ∧ g s ≤ lo}.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg t lo
    exact ⟨s, hs1, le_of_lt hs2⟩
  have hsp := hitBelow_spec hg.cont t lo hne
  apply le_antisymm
  · exact sInf_le ⟨ENNReal.coe_le_coe.mpr hsp.1, hitBelow g t lo, rfl, hsp.2.1⟩
  · refine le_sInf ?_
    rintro _ ⟨hts, u, rfl, hgu⟩
    exact ENNReal.coe_le_coe.mpr (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨ENNReal.coe_le_coe.mp hts, hgu⟩)

lemma hitAboveTop_eq_coe {g : ℝ≥0 → ℝ} (hg : GoodPath g) (t : ℝ≥0) (hi : ℝ) :
    hitAboveTop g (t : ℝ≥0∞) hi = (hitAbove g t hi : ℝ≥0∞) := by
  have hne : {s : ℝ≥0 | t ≤ s ∧ hi ≤ g s}.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg t hi
    exact ⟨s, hs1, le_of_lt hs2⟩
  have hsp := hitAbove_spec hg.cont t hi hne
  apply le_antisymm
  · exact sInf_le ⟨ENNReal.coe_le_coe.mpr hsp.1, hitAbove g t hi, rfl, hsp.2.1⟩
  · refine le_sInf ?_
    rintro _ ⟨hts, u, rfl, hgu⟩
    exact ENNReal.coe_le_coe.mpr (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨ENNReal.coe_le_coe.mp hts, hgu⟩)

lemma hitExitTop_eq_coe {g : ℝ≥0 → ℝ} (hg : GoodPath g) (t : ℝ≥0) (lo hi : ℝ) :
    hitExitTop g (t : ℝ≥0∞) lo hi = (hitExit g t lo hi : ℝ≥0∞) := by
  unfold hitExitTop
  rw [hitBelowTop_eq_coe hg t lo, hitAboveTop_eq_coe hg t hi, ← ENNReal.coe_min]
  congr 1
  have hne1 : {s : ℝ≥0 | t ≤ s ∧ g s ≤ lo}.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_below_after hg t lo; exact ⟨s, hs1, le_of_lt hs2⟩
  have hne2 : {s : ℝ≥0 | t ≤ s ∧ hi ≤ g s}.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := goodPath_unbdd_above_after hg t hi; exact ⟨s, hs1, le_of_lt hs2⟩
  have hsp1 := hitBelow_spec hg.cont t lo hne1
  have hsp2 := hitAbove_spec hg.cont t hi hne2
  have hneE : {s : ℝ≥0 | t ≤ s ∧ (g s ≤ lo ∨ hi ≤ g s)}.Nonempty :=
    ⟨hitBelow g t lo, hsp1.1, Or.inl hsp1.2.1⟩
  have hspE := hitExit_spec hg.cont t lo hi hneE
  apply le_antisymm
  · rcases hspE.2.1 with hlo | hhi
    · exact le_trans (min_le_left _ _) (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hspE.1, hlo⟩)
    · exact le_trans (min_le_right _ _) (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hspE.1, hhi⟩)
  · exact le_min
      (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hsp1.1, Or.inl hsp1.2.1⟩)
      (csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hsp2.1, Or.inr hsp2.2.1⟩)

lemma recSeqTop_eq_recSeq {g : ℝ≥0 → ℝ} (hg : GoodPath g) {a₀ b₀ : ℝ≥0} (hab : a₀ < b₀) :
    ∀ k : ℕ,
      let st := recSeq g a₀ b₀ k
      let stT := recSeqTop g a₀ b₀ k
      stT.b = (st.b : ℝ≥0∞) ∧ stT.m = st.m ∧ stT.M = st.M ∧
      stT.τ = (st.τ : ℝ≥0∞) ∧ stT.bit = st.bit := by
  intro k
  induction k with
  | zero =>
    dsimp [recSeq, recSeqTop, initState, initStateTop]
    rw [hitExitTop_eq_coe hg b₀]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp; rfl
  | succ k ih =>
    rcases ih with ⟨hb, hm, hM, hτ, hbit⟩
    set s₁ := recSeq g a₀ b₀ k
    set sT := recSeqTop g a₀ b₀ k
    show (nextStateTop g sT).b = ((nextState g s₁).b : ℝ≥0∞) ∧
      (nextStateTop g sT).m = (nextState g s₁).m ∧
      (nextStateTop g sT).M = (nextState g s₁).M ∧
      (nextStateTop g sT).τ = ((nextState g s₁).τ : ℝ≥0∞) ∧
      (nextStateTop g sT).bit = (nextState g s₁).bit
    dsimp [nextStateTop, nextState]
    rw [hbit, hτ, hm, hM]
    by_cases hbt : s₁.bit = true
    · simp only [hbt, ↓reduceIte, hitBelowTop_eq_coe hg, hitAboveTop_eq_coe hg,
        hitExitTop_eq_coe hg, sSupTop, sInfTop, ENNReal.coe_ne_top, ENNReal.toNNReal_coe, and_self]
    · have hbf : s₁.bit = false := Bool.eq_false_iff.mpr hbt
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hitBelowTop_eq_coe hg, hitAboveTop_eq_coe hg,
        hitExitTop_eq_coe hg, sSupTop, sInfTop, ENNReal.coe_ne_top, ENNReal.toNNReal_coe, and_self]

/-! ### Reverse-Fatou Dyadic Strong Markov Tube Lower Bound -/

lemma continuous_pwLinear4 (slopes : Fin 4 → ℝ) : Continuous (pwLinear4 slopes) := by
  have heq : pwLinear4 slopes = fun t =>
      slopes 0 * min t 1 + slopes 1 * max (min t 2 - 1) 0 +
      slopes 2 * max (min t 3 - 2) 0 + slopes 3 * max (t - 3) 0 := by
    ext t
    unfold pwLinear4
    by_cases h1 : t ≤ 1
    · have h2 : t ≤ 2 := by linarith
      have h3 : t ≤ 3 := by linarith
      simp only [h1, ↓reduceIte, min_eq_left h1, min_eq_left h2, min_eq_left h3,
        max_eq_right (show t - 1 ≤ 0 by linarith),
        max_eq_right (show t - 2 ≤ 0 by linarith),
        max_eq_right (show t - 3 ≤ 0 by linarith)]
      ring
    · by_cases h2 : t ≤ 2
      · have h3 : t ≤ 3 := by linarith
        simp only [h1, h2, ↓reduceIte, min_eq_right (le_of_not_ge h1),
          min_eq_left h2, min_eq_left h3,
          max_eq_left (show 0 ≤ t - 1 by linarith),
          max_eq_right (show t - 2 ≤ 0 by linarith),
          max_eq_right (show t - 3 ≤ 0 by linarith)]
        ring
      · by_cases h3 : t ≤ 3
        · simp only [h1, h2, h3, ↓reduceIte,
            min_eq_right (show (1 : ℝ) ≤ t by linarith),
            min_eq_right (le_of_not_ge h2), min_eq_left h3,
            max_eq_left (show (0 : ℝ) ≤ 2 - 1 by norm_num),
            max_eq_left (show 0 ≤ t - 2 by linarith),
            max_eq_right (show t - 3 ≤ 0 by linarith)]
          ring
        · simp only [h1, h2, h3, ↓reduceIte,
            min_eq_right (show (1 : ℝ) ≤ t by linarith),
            min_eq_right (show (2 : ℝ) ≤ t by linarith),
            min_eq_right (le_of_not_ge h3),
            max_eq_left (show (0 : ℝ) ≤ 2 - 1 by norm_num),
            max_eq_left (show (0 : ℝ) ≤ 3 - 2 by norm_num),
            max_eq_left (show 0 ≤ t - 3 by linarith)]
          ring
  rw [heq]; fun_prop

lemma measurableSet_future_tube {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun s => W s ω) (t₀ : ℝ≥0) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (slopes : Fin 4 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    MeasurableSet[future W t₀]
      {ω | ∀ s : ℝ≥0, s ≤ 4 →
        |h₀⁻¹ * (W (t₀ + ⟨h₀ ^ 2, sq_nonneg h₀⟩ * s) ω - W t₀ ω) - pwLinear4 slopes (s : ℝ)| < δ} := by
  let h2 : ℝ≥0 := ⟨h₀ ^ 2, sq_nonneg h₀⟩
  have heq : {ω | ∀ s : ℝ≥0, s ≤ 4 →
        |h₀⁻¹ * (W (t₀ + h2 * s) ω - W t₀ ω) - pwLinear4 slopes (s : ℝ)| < δ} =
      ⋃ n : ℕ, ⋂ q : {q : ℚ // (0 : ℚ) ≤ q ∧ Real.toNNReal q ≤ 4},
        {ω | |h₀⁻¹ * (W (t₀ + h2 * Real.toNNReal q.1) ω - W t₀ ω) -
              pwLinear4 slopes (Real.toNNReal q.1 : ℝ)| ≤ δ - 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      let ψ : ℝ≥0 → ℝ := fun s =>
        |h₀⁻¹ * (W (t₀ + h2 * s) ω - W t₀ ω) - pwLinear4 slopes (s : ℝ)|
      have hψ_cont : Continuous ψ := by
        have h1 : Continuous fun s : ℝ≥0 => W (t₀ + h2 * s) ω :=
          (hcont ω).comp (continuous_const.add (continuous_const.mul continuous_id))
        have h2' : Continuous fun s : ℝ≥0 => pwLinear4 slopes (s : ℝ) :=
          (continuous_pwLinear4 slopes).comp NNReal.continuous_coe
        exact continuous_abs.comp ((continuous_const.mul (h1.sub continuous_const)).sub h2')
      obtain ⟨smax, hsmax_mem, hsmax⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ≥0), le_rfl, zero_le⟩ hψ_cont.continuousOn
      have hlt : ψ smax < δ := h smax hsmax_mem.2
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ - ψ smax))
      refine ⟨n, fun q => ?_⟩
      have hq_mem : Real.toNNReal q.1 ∈ Icc (0 : ℝ≥0) 4 := ⟨zero_le, q.2.2⟩
      have hle_max : ψ (Real.toNNReal q.1) ≤ ψ smax := hsmax hq_mem
      have hpos : 0 < δ - ψ smax := sub_pos.mpr hlt
      have hdiv : 1 / ((n : ℝ) + 1) < δ - ψ smax := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hn
        nlinarith
      linarith
    · rintro ⟨n, hall⟩ s hs4
      let ψ : ℝ≥0 → ℝ := fun u =>
        |h₀⁻¹ * (W (t₀ + h2 * u) ω - W t₀ ω) - pwLinear4 slopes (u : ℝ)|
      have hψ_cont : Continuous ψ := by
        have h1 : Continuous fun u : ℝ≥0 => W (t₀ + h2 * u) ω :=
          (hcont ω).comp (continuous_const.add (continuous_const.mul continuous_id))
        have h2' : Continuous fun u : ℝ≥0 => pwLinear4 slopes (u : ℝ) :=
          (continuous_pwLinear4 slopes).comp NNReal.continuous_coe
        exact continuous_abs.comp ((continuous_const.mul (h1.sub continuous_const)).sub h2')
      have hle_sub : ψ s ≤ δ - 1 / ((n : ℝ) + 1) := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨r, hr_pos, hrc⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt ε hε
        let lo : ℝ := max 0 ((s : ℝ) - r / 2)
        let hi : ℝ := min 4 ((s : ℝ) + r / 2)
        have hlohi : lo < hi := by
          simp only [lo, hi, max_lt_iff, lt_min_iff]
          exact ⟨⟨by norm_num, by linarith [s.2]⟩,
                 ⟨by linarith [NNReal.coe_le_coe.mpr hs4], by linarith⟩⟩
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlohi
        have hq_r : (0 : ℝ) ≤ (q : ℝ) := le_trans (le_max_left _ _) (le_of_lt hq1)
        have hq_nn : (0 : ℚ) ≤ q := by exact_mod_cast hq_r
        have hq_le4 : Real.toNNReal q ≤ 4 := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_r]
          exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
        have hdist : dist (Real.toNNReal q) s < r := by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_r, abs_lt]
          constructor <;> linarith [le_max_right (0 : ℝ) ((s : ℝ) - r / 2),
            min_le_right (4 : ℝ) ((s : ℝ) + r / 2)]
        have hgd : |ψ (Real.toNNReal q) - ψ s| < ε := by simpa [Real.dist_eq] using hrc hdist
        linarith [(abs_lt.mp hgd).1, hall ⟨q, hq_nn, hq_le4⟩]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  have hinc := measurable_future_inc W (show t₀ ≤ t₀ + h2 * Real.toNNReal q.1 from le_add_right le_rfl)
  have hf : Measurable[future W t₀] (fun ω =>
      |h₀⁻¹ * (W (t₀ + h2 * Real.toNNReal q.1) ω - W t₀ ω) -
        pwLinear4 slopes (Real.toNNReal q.1 : ℝ)|) :=
    continuous_abs.measurable.comp ((measurable_const.mul hinc).sub measurable_const)
  exact measurableSet_le hf measurable_const

/-- Reverse-Fatou dyadic Strong Markov tube lower bound: for any `StoppingAfter W q₄` time `T`,
any event `A` adapted to `T` on which `q₄ ≤ T < ⊤` and `0 < H`, and any `slopes : Fin 4 → ℝ`,
the rescaled post-`T` path falls in the `0.1`-tube around `pwLinear4 slopes` with probability
at least `c₀ * P A`, where `c₀ > 0` is the universal `0.08`-tube constant from `brownian_tube_pos`. -/
lemma strong_markov_tube_lb {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (h0 : ∀ ω, W 0 ω = 0)
    {q₄ : ℝ≥0} {T : Ω → ℝ≥0∞} (hT : StoppingAfter W q₄ T)
    {A : Set Ω} (hA_meas : ∀ t : ℝ≥0, q₄ ≤ t → MeasurableSet[filt W t] (A ∩ {ω | T ω ≤ (t : ℝ≥0∞)}))
    (hA_ge : ∀ ω ∈ A, (q₄ : ℝ≥0∞) ≤ T ω) (hA_fin : ∀ ω ∈ A, T ω ≠ ⊤)
    {H : Ω → ℝ} (hH_meas : MeasurableAfter W q₄ T H) (hH_pos : ∀ ω ∈ A, 0 < H ω)
    (slopes : Fin 4 → ℝ) {c₀ : ℝ≥0∞}
    (hc₀_lb : ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {W' : ℝ≥0 → Ω' → ℝ}, IsBM P' W' → (∀ ω, W' 0 ω = 0) →
      c₀ ≤ P' {ω | ∀ t : ℝ≥0, t ≤ 4 → |W' t ω - pwLinear4 slopes (t : ℝ)| < 0.08}) :
    c₀ * P A ≤ P (A ∩ {ω | ∀ s : ℝ≥0, s ≤ 4 →
      |(H ω)⁻¹ * (W ((T ω).toNNReal + ⟨(H ω) ^ 2, sq_nonneg _⟩ * s) ω - W (T ω).toNNReal ω) -
        pwLinear4 slopes (s : ℝ)| < 0.1}) := by
  let E : Set Ω := A ∩ {ω | ∀ s : ℝ≥0, s ≤ 4 →
    |(H ω)⁻¹ * (W ((T ω).toNNReal + ⟨(H ω) ^ 2, sq_nonneg _⟩ * s) ω - W (T ω).toNNReal ω) -
      pwLinear4 slopes (s : ℝ)| < 0.1}
  -- Dyadic upward approximations
  let tval : ℕ → ℕ → ℝ≥0 := fun m j => (j : ℝ≥0) / (2 : ℝ≥0) ^ m
  let hval : ℕ → ℕ → ℝ := fun m l => (l : ℝ) / (2 : ℝ) ^ m
  let Cell : ℕ → ℕ × ℕ → Set Ω := fun m p =>
    A ∩ {ω | ⌊(2 : ℝ) ^ m * ((T ω).toNNReal : ℝ)⌋₊ + 1 = p.1 ∧
             ⌊(2 : ℝ) ^ m * H ω⌋₊ + 1 = p.2}
  let Tube : ℕ → ℕ × ℕ → Set Ω := fun m p =>
    {ω | ∀ s : ℝ≥0, s ≤ 4 →
      |(hval m p.2)⁻¹ * (W (tval m p.1 + ⟨(hval m p.2) ^ 2, sq_nonneg _⟩ * s) ω - W (tval m p.1) ω) -
        pwLinear4 slopes (s : ℝ)| < 0.08}
  let G : ℕ → Set Ω := fun m => ⋃ p : ℕ × ℕ, Cell m p ∩ Tube m p
  -- Check Cell m p is filt W (tval m p.1)-measurable (for p.1 ≥ 1 and q₄ ≤ tval m p.1; empty otherwise!)
  have hCell_filt : ∀ m (p : ℕ × ℕ), MeasurableSet[filt W (tval m p.1)] (Cell m p) := by
    intro m ⟨j, l⟩
    by_cases hEmpty : j = 0 ∨ l = 0 ∨ tval m j < q₄
    · have hem : Cell m (j, l) = ∅ := by
        ext ω; simp only [Cell, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hA, hj, hl⟩
        rcases hEmpty with rfl | rfl | hlt
        · omega
        · omega
        · have hge : (q₄ : ℝ) ≤ ((T ω).toNNReal : ℝ) := NNReal.coe_le_coe.mpr (by
            rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hA_fin ω hA)]
            exact hA_ge ω hA)
          have h1 : (2 : ℝ) ^ m * ((T ω).toNNReal : ℝ) < (j : ℝ) := by
            have := Nat.lt_floor_add_one ((2 : ℝ) ^ m * ((T ω).toNNReal : ℝ))
            rw [← Nat.cast_add_one, hj] at this; exact this
          have h2 : (j : ℝ) / (2 : ℝ) ^ m < (q₄ : ℝ) := by
            have := NNReal.coe_lt_coe.mpr hlt
            simpa [tval, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow] using this
          have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have h3 := (div_lt_iff₀ hpos).mp h2
          nlinarith
      rw [hem]; exact @MeasurableSet.empty _ (filt W (tval m j))
    · push Not at hEmpty
      rcases hEmpty with ⟨hj0, hl0, hqj⟩
      let t_lo : ℝ≥0 := ((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m
      let t_hi : ℝ≥0 := tval m j
      have hlo_le : t_lo ≤ t_hi := by
        dsimp [t_lo, t_hi, tval]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) zero_le
      have heq_cell : Cell m (j, l) =
          (A ∩ {ω | T ω ≤ (t_hi : ℝ≥0∞)}) ∩
          {ω | T ω < (t_hi : ℝ≥0∞)} ∩
          {ω | T ω < (t_lo : ℝ≥0∞)}ᶜ ∩
          ({ω | H ω ∈ Ico (((l - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ((l : ℝ) / (2 : ℝ) ^ m)} ∩
           {ω | T ω ≤ (t_hi : ℝ≥0∞)}) := by
        ext ω
        simp only [Cell, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_Ico]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        constructor
        · rintro ⟨hA, hj_eq, hl_eq⟩
          have hfin := hA_fin ω hA
          have hT_ge : ((j - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * ((T ω).toNNReal : ℝ) := by
            have : j - 1 = ⌊(2 : ℝ) ^ m * ((T ω).toNNReal : ℝ)⌋₊ := by omega
            rw [this]; exact Nat.floor_le (by positivity)
          have hT_lt : (2 : ℝ) ^ m * ((T ω).toNNReal : ℝ) < (j : ℝ) := by
            have := Nat.lt_floor_add_one ((2 : ℝ) ^ m * ((T ω).toNNReal : ℝ))
            rw [← Nat.cast_add_one, hj_eq] at this; exact this
          have hH_ge : ((l - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * H ω := by
            have : l - 1 = ⌊(2 : ℝ) ^ m * H ω⌋₊ := by omega
            rw [this]; exact Nat.floor_le (by positivity [hH_pos ω hA])
          have hH_lt : (2 : ℝ) ^ m * H ω < (l : ℝ) := by
            have := Nat.lt_floor_add_one ((2 : ℝ) ^ m * H ω)
            rw [← Nat.cast_add_one, hl_eq] at this; exact this
          have hT_lt_hi : T ω < (t_hi : ℝ≥0∞) := by
            rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
            simp only [t_hi, tval, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
            rw [lt_div_iff₀ h2pos]; linarith
          have hT_ge_lo : ¬ T ω < (t_lo : ℝ≥0∞) := not_lt.mpr (by
            rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
            simp only [t_lo, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
            rw [div_le_iff₀ h2pos]; linarith)
          refine ⟨⟨⟨⟨hA, le_of_lt hT_lt_hi⟩, hT_lt_hi⟩, hT_ge_lo⟩,
            ⟨(div_le_iff₀ h2pos).mpr (by linarith), (lt_div_iff₀ h2pos).mpr (by linarith)⟩,
            le_of_lt hT_lt_hi⟩
        · rintro ⟨⟨⟨⟨hA, _⟩, hT_lt_hi⟩, hT_ge_lo⟩, ⟨hH_ge, hH_lt⟩, _⟩
          have hfin := hA_fin ω hA
          have hT_lo' : (t_lo : ℝ) ≤ ((T ω).toNNReal : ℝ) := NNReal.coe_le_coe.mpr (by
            rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
            exact not_lt.mp hT_ge_lo)
          have hT_hi' : ((T ω).toNNReal : ℝ) < (t_hi : ℝ) := NNReal.coe_lt_coe.mpr (by
            rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin]
            exact hT_lt_hi)
          simp only [t_lo, t_hi, tval, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] at hT_lo' hT_hi'
          have h1 : ((j - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * ((T ω).toNNReal : ℝ) := by
            have := (div_le_iff₀ h2pos).mp hT_lo'; linarith
          have h2 : (2 : ℝ) ^ m * ((T ω).toNNReal : ℝ) < ((j - 1 : ℕ) : ℝ) + 1 := by
            have := (lt_div_iff₀ h2pos).mp hT_hi'
            have hj1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
              rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj0)]; push_cast; ring
            linarith
          have hj_fl : ⌊(2 : ℝ) ^ m * ((T ω).toNNReal : ℝ)⌋₊ = j - 1 :=
            Nat.floor_eq_iff (by positivity) |>.mpr ⟨h1, h2⟩
          have h3 : ((l - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * H ω := by
            have := (div_le_iff₀ h2pos).mp hH_ge; linarith
          have h4 : (2 : ℝ) ^ m * H ω < ((l - 1 : ℕ) : ℝ) + 1 := by
            have := (lt_div_iff₀ h2pos).mp hH_lt
            have hl1 : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by
              rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hl0)]; push_cast; ring
            linarith
          have hl_fl : ⌊(2 : ℝ) ^ m * H ω⌋₊ = l - 1 :=
            Nat.floor_eq_iff (by positivity [hH_pos ω hA]) |>.mpr ⟨h3, h4⟩
          exact ⟨hA, by omega, by omega⟩
      rw [heq_cell]
      exact (((hA_meas t_hi hqj).inter (stoppingAfter_lt hT hqj le_rfl)).inter
        (stoppingAfter_lt hT hqj hlo_le).compl).inter
        (hH_meas t_hi hqj _ measurableSet_Ico)
  -- For each m, P (G m) ≥ c₀ * P A
  have hG_meas : ∀ m, MeasurableSet (G m) := fun m => by
    refine MeasurableSet.iUnion fun p => ?_
    by_cases hp : p.2 = 0
    · have hem : Cell m p = ∅ := by
        ext ω; simp [Cell, hp]
      rw [hem, empty_inter]; exact MeasurableSet.empty
    · exact (filt_le hW (tval m p.1) _ (hCell_filt m p)).inter
        (future_le hW (tval m p.1) _
          (measurableSet_future_tube hW.2.2.1 (tval m p.1)
            (show 0 < hval m p.2 by dsimp [hval]; positivity) slopes (by norm_num)))
  have hG_lb : ∀ m : ℕ, c₀ * P A ≤ P (G m) := by
    intro m
    have hCell_disj : Pairwise (Function.onFun Disjoint (Cell m)) := by
      intro p₁ p₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
      exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
    have hCell_union : (⋃ p : ℕ × ℕ, Cell m p) = A := by
      ext ω; simp only [Cell, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨_, hA, _⟩; exact hA
      · intro hA; exact ⟨⟨⌊(2 : ℝ) ^ m * ((T ω).toNNReal : ℝ)⌋₊ + 1,
          ⌊(2 : ℝ) ^ m * H ω⌋₊ + 1⟩, hA, rfl, rfl⟩
    have hCT_disj : Pairwise (Function.onFun Disjoint fun p => Cell m p ∩ Tube m p) :=
      fun p₁ p₂ hne => (hCell_disj hne).mono inter_subset_left inter_subset_left
    have hCT_meas : ∀ p : ℕ × ℕ, MeasurableSet (Cell m p ∩ Tube m p) := fun p => by
      by_cases hp : p.2 = 0
      · have hem : Cell m p = ∅ := by ext ω; simp [Cell, hp]
        rw [hem, empty_inter]; exact MeasurableSet.empty
      · exact (filt_le hW (tval m p.1) _ (hCell_filt m p)).inter
          (future_le hW (tval m p.1) _
            (measurableSet_future_tube hW.2.2.1 (tval m p.1)
              (show 0 < hval m p.2 by dsimp [hval]; positivity) slopes (by norm_num)))
    have hCell_meas : ∀ p : ℕ × ℕ, MeasurableSet (Cell m p) :=
      fun p => filt_le hW (tval m p.1) _ (hCell_filt m p)
    have hterm : ∀ p : ℕ × ℕ, c₀ * P (Cell m p) ≤ P (Cell m p ∩ Tube m p) := by
      intro p
      by_cases hp : p.2 = 0
      · have hem : Cell m p = ∅ := by ext ω; simp [Cell, hp]
        simp [hem]
      · have hh_pos : 0 < hval m p.2 := by dsimp [hval]; positivity
        have hTube_fut := measurableSet_future_tube hW.2.2.1 (tval m p.1) hh_pos slopes (δ := 0.08) (by norm_num)
        have hind := indep_filt_future hW h0 (tval m p.1)
        rw [(Indep_iff _ _ _).mp hind _ _ (hCell_filt m p) hTube_fut, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        let h2p : ℝ≥0 := ⟨(hval m p.2) ^ 2, sq_nonneg _⟩
        let W' : ℝ≥0 → Ω → ℝ := fun s ω =>
          (hval m p.2)⁻¹ * (W (tval m p.1 + h2p * s) ω - W (tval m p.1) ω)
        have hW' : IsBM P W' := isBM_rescale (isBM_shift hW (tval m p.1)) hh_pos
        have hW'0 : ∀ ω, W' 0 ω = 0 := fun ω => by simp [W']
        exact hc₀_lb hW' hW'0
    calc c₀ * P A = c₀ * P (⋃ p : ℕ × ℕ, Cell m p) := by rw [hCell_union]
      _ = c₀ * ∑' p : ℕ × ℕ, P (Cell m p) := by rw [measure_iUnion hCell_disj hCell_meas]
      _ = ∑' p : ℕ × ℕ, c₀ * P (Cell m p) := by rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' p : ℕ × ℕ, P (Cell m p ∩ Tube m p) := ENNReal.tsum_le_tsum hterm
      _ = P (G m) := (measure_iUnion hCT_disj hCT_meas).symm
  -- Reverse Fatou: U n := ⋃ m ≥ n, G m satisfies P (⋂ n, U n) ≥ c₀ * P A
  let U : ℕ → Set Ω := fun n => ⋃ m ≥ n, G m
  have hU_meas : ∀ n, MeasurableSet (U n) := fun n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hG_meas m
  have hU_anti : Antitone U := fun m n hmn =>
    iUnion₂_mono' fun k hk => ⟨k, le_trans hmn hk, subset_rfl⟩
  have hU_lb : ∀ n, c₀ * P A ≤ P (U n) := fun n =>
    le_trans (hG_lb n) (measure_mono (subset_iUnion₂_of_subset n le_rfl subset_rfl))
  have hlim_lb : c₀ * P A ≤ P (⋂ n : ℕ, U n) := by
    have htend := tendsto_measure_iInter_atTop (μ := P)
      (fun n => (hU_meas n).nullMeasurableSet) hU_anti
      ⟨0, ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one (s := U 0))⟩
    exact ge_of_tendsto htend (Eventually.of_forall hU_lb)
  -- Deterministic continuity: ⋂ n, U n ⊆ E!
  have hsub : (⋂ n : ℕ, U n) ⊆ E := by
    intro ω hω
    rw [mem_iInter] at hω
    have hA : ω ∈ A := by
      obtain ⟨m, _, hm⟩ := mem_iUnion₂.mp (hω 0)
      obtain ⟨p, hCell, _⟩ := mem_iUnion.mp hm
      exact hCell.1
    refine ⟨hA, ?_⟩
    set t₀ := (T ω).toNNReal
    set h₀ := H ω
    have hh₀ : 0 < h₀ := hH_pos ω hA
    let K : Set ℝ≥0 := Icc 0 (t₀ + 1 + NNReal.mk ((h₀ + 1) ^ 2) (sq_nonneg _) * 4)
    have hK_uc : UniformContinuousOn (fun t => W t ω) K :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hW.2.2.1 ω).continuousOn
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hK_uc (0.005 * h₀) (by positivity)
    obtain ⟨B, hB⟩ := (isCompact_Icc.image (hW.2.2.1 ω)).isBounded.subset_closedBall 0
    have hB_nn : 0 ≤ max B 0 := le_max_right B 0
    let M_b : ℝ := max B 0
    -- Choose N large enough so 1 / 2^N is tiny
    let thresh : ℝ := min (min 1 (δ / (2 + 4 * (2 * h₀ + 1))))
      (0.005 * h₀ ^ 2 / (2 * M_b + 0.01 * h₀ + 1))
    have hthresh : 0 < thresh :=
      lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / thresh)
    obtain ⟨m, hmN, hmG⟩ := mem_iUnion₂.mp (hω N)
    obtain ⟨⟨j, l⟩, ⟨_, hj_eq, hl_eq⟩, hTube⟩ := mem_iUnion.mp hmG
    change ⌊(2 : ℝ) ^ m * (t₀ : ℝ)⌋₊ + 1 = j at hj_eq
    change ⌊(2 : ℝ) ^ m * h₀⌋₊ + 1 = l at hl_eq
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hinv2_lt : 1 / (2 : ℝ) ^ m < thresh := by
      have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
      have h1 : 1 / thresh < (2 : ℝ) ^ m := lt_trans hN (lt_of_le_of_lt (Nat.cast_le.mpr hmN) hm_lt)
      rw [div_lt_iff₀ h2pos]; have := (div_lt_iff₀ hthresh).mp h1; linarith only [this, hthresh]
    have hinv2_lt1 : 1 / (2 : ℝ) ^ m < 1 :=
      lt_of_lt_of_le hinv2_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have ht_lo : (t₀ : ℝ) < (tval m j : ℝ) := by
      simp only [tval, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      rw [lt_div_iff₀ h2pos]
      have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ m * (t₀ : ℝ))
      rw [← Nat.cast_add_one, hj_eq] at h1; linarith only [h1]
    have ht_hi : (tval m j : ℝ) ≤ (t₀ : ℝ) + 1 / (2 : ℝ) ^ m := by
      simp only [tval, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      have h1 : ((j - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * (t₀ : ℝ) := by
        have : j - 1 = ⌊(2 : ℝ) ^ m * (t₀ : ℝ)⌋₊ := by omega
        rw [this]; exact Nat.floor_le (by positivity)
      have hj1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring
      rw [div_le_iff₀ h2pos]
      have hmul : ((t₀ : ℝ) + 1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m = (2 : ℝ) ^ m * (t₀ : ℝ) + 1 := by
        field_simp
      linarith only [h1, hj1, hmul]
    have hh_lo : h₀ < hval m l := by
      dsimp [hval]; rw [lt_div_iff₀ h2pos]
      have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ m * h₀)
      rw [← Nat.cast_add_one, hl_eq] at h1; linarith only [h1]
    have hh_hi : hval m l ≤ h₀ + 1 / (2 : ℝ) ^ m := by
      dsimp [hval]
      have h1 : ((l - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * h₀ := by
        have : l - 1 = ⌊(2 : ℝ) ^ m * h₀⌋₊ := by omega
        rw [this]; exact Nat.floor_le (by positivity)
      have hl1 : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ l)]; push_cast; ring
      rw [div_le_iff₀ h2pos]
      have hmul : (h₀ + 1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m = (2 : ℝ) ^ m * h₀ + 1 := by
        field_simp
      linarith only [h1, hl1, hmul]
    have hdist_t : dist (tval m j) t₀ < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (by linarith only [ht_lo])]
      have hle_d : 1 / (2 : ℝ) ^ m < δ / (2 + 4 * (2 * h₀ + 1)) :=
        lt_of_lt_of_le hinv2_lt (le_trans (min_le_left _ _) (min_le_right _ _))
      have hpos_d : (0 : ℝ) < 2 + 4 * (2 * h₀ + 1) := by linarith only [hh₀]
      have hmul_d := (lt_div_iff₀ hpos_d).mp hle_d
      have hinv_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      nlinarith only [ht_hi, hmul_d, hh₀, hinv_pos]
    have ht0_K : t₀ ∈ K := ⟨zero_le, le_trans (le_add_right le_rfl) (le_add_right le_rfl)⟩
    have htm_K : tval m j ∈ K := by
      refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, NNReal.coe_ofNat]
      nlinarith only [ht_hi, hinv2_lt1, sq_nonneg (h₀ + 1)]
    have hWt_close : |W (tval m j) ω - W t₀ ω| < 0.005 * h₀ := by
      simpa [Real.dist_eq] using huc (tval m j) htm_K t₀ ht0_K hdist_t
    intro s hs4
    let u₀ : ℝ≥0 := t₀ + NNReal.mk (h₀ ^ 2) (sq_nonneg h₀) * s
    let um : ℝ≥0 := tval m j + NNReal.mk ((hval m l) ^ 2) (sq_nonneg _) * s
    have hu0_K : u₀ ∈ K := by
      refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe]
      simp only [u₀, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, NNReal.coe_ofNat]
      have hs_r : (s : ℝ) ≤ 4 := NNReal.coe_le_coe.mpr hs4
      nlinarith only [hs_r, hh₀, s.2]
    have hum_K : um ∈ K := by
      refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe]
      simp only [um, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, NNReal.coe_ofNat]
      have hs_r : (s : ℝ) ≤ 4 := NNReal.coe_le_coe.mpr hs4
      have hh_lt1 : hval m l ≤ h₀ + 1 := by linarith only [hh_hi, hinv2_lt1]
      have hsq : (hval m l) ^ 2 ≤ (h₀ + 1) ^ 2 := by nlinarith only [hh_lo, hh_lt1, hh₀]
      nlinarith only [ht_hi, hinv2_lt1, hsq, hs_r, s.2]
    have hdist_u : dist um u₀ < δ := by
      rw [NNReal.dist_eq]
      simp only [um, u₀, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
      have hsq_diff : (hval m l) ^ 2 - h₀ ^ 2 ≤ (2 * h₀ + 1) * (1 / (2 : ℝ) ^ m) := by
        have h1 : hval m l - h₀ ≤ 1 / (2 : ℝ) ^ m := by linarith only [hh_hi]
        have h2 : hval m l + h₀ ≤ 2 * h₀ + 1 := by linarith only [hh_hi, hinv2_lt1]
        calc (hval m l) ^ 2 - h₀ ^ 2 = (hval m l + h₀) * (hval m l - h₀) := by ring
          _ ≤ (2 * h₀ + 1) * (1 / (2 : ℝ) ^ m) :=
            mul_le_mul h2 h1 (by linarith only [hh_lo]) (by linarith only [hh₀])
      have hdiff_nn : 0 ≤ (tval m j : ℝ) + (hval m l) ^ 2 * (s : ℝ) - ((t₀ : ℝ) + h₀ ^ 2 * (s : ℝ)) := by
        have : h₀ ^ 2 ≤ (hval m l) ^ 2 := by nlinarith only [hh_lo, hh₀]
        nlinarith only [ht_lo, this, s.2]
      rw [abs_of_nonneg hdiff_nn]
      have hs_r : (s : ℝ) ≤ 4 := NNReal.coe_le_coe.mpr hs4
      have hle_d : 1 / (2 : ℝ) ^ m < δ / (2 + 4 * (2 * h₀ + 1)) :=
        lt_of_lt_of_le hinv2_lt (le_trans (min_le_left _ _) (min_le_right _ _))
      have hpos_d : (0 : ℝ) < 2 + 4 * (2 * h₀ + 1) := by linarith only [hh₀]
      have hmul_d := (lt_div_iff₀ hpos_d).mp hle_d
      have hinv_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      have hterm_s : ((hval m l) ^ 2 - h₀ ^ 2) * (s : ℝ) ≤ (2 * h₀ + 1) * (1 / (2 : ℝ) ^ m) * 4 := by
        have hstep1 : ((hval m l) ^ 2 - h₀ ^ 2) * (s : ℝ) ≤ ((2 * h₀ + 1) * (1 / (2 : ℝ) ^ m)) * (s : ℝ) :=
          mul_le_mul_of_nonneg_right hsq_diff s.2
        have hstep2 : ((2 * h₀ + 1) * (1 / (2 : ℝ) ^ m)) * (s : ℝ) ≤ ((2 * h₀ + 1) * (1 / (2 : ℝ) ^ m)) * 4 :=
          mul_le_mul_of_nonneg_left hs_r (by positivity)
        linarith only [hstep1, hstep2]
      linarith only [ht_hi, hterm_s, hmul_d, hh₀, hinv_pos]
    have hWu_close : |W um ω - W u₀ ω| < 0.005 * h₀ := by
      simpa [Real.dist_eq] using huc um hum_K u₀ hu0_K hdist_u
    have htube_s : |(hval m l)⁻¹ * (W um ω - W (tval m j) ω) - pwLinear4 slopes (s : ℝ)| < 0.08 :=
      hTube s hs4
    have hWum_bd : |W um ω| ≤ M_b := by
      have hmem := hB ⟨um, hum_K, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact le_trans hmem (le_max_left B 0)
    have hWtm_bd : |W (tval m j) ω| ≤ M_b := by
      have hmem := hB ⟨tval m j, htm_K, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact le_trans hmem (le_max_left B 0)
    have hdiff_inc : |(W u₀ ω - W t₀ ω) - (W um ω - W (tval m j) ω)| < 0.01 * h₀ := by
      have heq : (W u₀ ω - W t₀ ω) - (W um ω - W (tval m j) ω) =
          (W (tval m j) ω - W t₀ ω) - (W um ω - W u₀ ω) := by ring
      rw [heq]
      exact lt_of_le_of_lt (abs_sub _ _) (by linarith only [hWt_close, hWu_close])
    have hterm1 : |h₀⁻¹ * ((W u₀ ω - W t₀ ω) - (W um ω - W (tval m j) ω))| < 0.01 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hh₀)]
      have hmul := mul_lt_mul_of_pos_left hdiff_inc (inv_pos.mpr hh₀)
      have hcancel : h₀⁻¹ * (0.01 * h₀) = 0.01 := by field_simp [ne_of_gt hh₀]
      linarith only [hmul, hcancel]
    have hinv_diff : |h₀⁻¹ - (hval m l)⁻¹| ≤ (1 / (2 : ℝ) ^ m) / h₀ ^ 2 := by
      have hhm_pos : 0 < hval m l := lt_trans hh₀ hh_lo
      have heq : h₀⁻¹ - (hval m l)⁻¹ = (hval m l - h₀) / (h₀ * hval m l) := by
        field_simp [ne_of_gt hh₀, ne_of_gt hhm_pos]
      rw [heq, abs_of_nonneg (div_nonneg (by linarith only [hh_lo]) (by positivity))]
      have hden : h₀ ^ 2 ≤ h₀ * hval m l := by nlinarith only [hh_lo, hh₀]
      calc (hval m l - h₀) / (h₀ * hval m l)
          ≤ (1 / (2 : ℝ) ^ m) / (h₀ * hval m l) :=
            div_le_div_of_nonneg_right (by linarith only [hh_hi]) (by positivity)
        _ ≤ (1 / (2 : ℝ) ^ m) / h₀ ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh₀) hden
    have hterm2 : |(h₀⁻¹ - (hval m l)⁻¹) * (W um ω - W (tval m j) ω)| < 0.01 := by
      rw [abs_mul]
      have hinc_bd : |W um ω - W (tval m j) ω| ≤ 2 * M_b := by
        have hsub' := abs_sub (W um ω) (W (tval m j) ω)
        linarith only [hsub', hWum_bd, hWtm_bd]
      have hle_t : 1 / (2 : ℝ) ^ m < 0.005 * h₀ ^ 2 / (2 * M_b + 0.01 * h₀ + 1) :=
        lt_of_lt_of_le hinv2_lt (min_le_right _ _)
      have hden_pos : (0 : ℝ) < 2 * M_b + 0.01 * h₀ + 1 := by linarith only [hB_nn, hh₀]
      have hmul_t := (lt_div_iff₀ hden_pos).mp hle_t
      have hdiv_lt : (1 / (2 : ℝ) ^ m) / h₀ ^ 2 * (2 * M_b) < 0.01 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hh₀)]
        have hinv_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
        nlinarith only [hmul_t, hB_nn, hh₀, hinv_pos]
      have h1 : |h₀⁻¹ - (hval m l)⁻¹| * |W um ω - W (tval m j) ω| ≤
          (1 / (2 : ℝ) ^ m) / h₀ ^ 2 * (2 * M_b) :=
        mul_le_mul hinv_diff hinc_bd (abs_nonneg _) (by positivity)
      linarith only [h1, hdiv_lt]
    have hsplit : h₀⁻¹ * (W u₀ ω - W t₀ ω) - pwLinear4 slopes (s : ℝ) =
        (h₀⁻¹ * ((W u₀ ω - W t₀ ω) - (W um ω - W (tval m j) ω)) +
         (h₀⁻¹ - (hval m l)⁻¹) * (W um ω - W (tval m j) ω)) +
        ((hval m l)⁻¹ * (W um ω - W (tval m j) ω) - pwLinear4 slopes (s : ℝ)) := by ring
    change |h₀⁻¹ * (W u₀ ω - W t₀ ω) - pwLinear4 slopes (s : ℝ)| < 0.1
    rw [hsplit]
    have h1 := abs_add_le
      (h₀⁻¹ * ((W u₀ ω - W t₀ ω) - (W um ω - W (tval m j) ω)) +
       (h₀⁻¹ - (hval m l)⁻¹) * (W um ω - W (tval m j) ω))
      ((hval m l)⁻¹ * (W um ω - W (tval m j) ω) - pwLinear4 slopes (s : ℝ))
    have h2 := abs_add_le
      (h₀⁻¹ * ((W u₀ ω - W t₀ ω) - (W um ω - W (tval m j) ω)))
      ((h₀⁻¹ - (hval m l)⁻¹) * (W um ω - W (tval m j) ω))
    linarith only [h1, h2, hterm1, hterm2, htube_s]
  exact le_trans hlim_lb (measure_mono hsub)

/-! ### Geometric decay, Fubini, and main theorem -/

/-- For fixed rational intervals `[q₁, q₂]` and `[q₃, q₄]` (`0 ≤ q₁ ≤ q₂ < q₃ ≤ q₄`) and any
fixed target bit sequence `bits : ℕ → Bool`, the probability that a Brownian path matches `bits`
at all steps is `0`. -/
lemma prob_bit_match_eq_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (h0 : ∀ ω, W 0 ω = 0)
    {q₁ q₂ q₃ q₄ : ℚ} (hq1 : (0 : ℚ) ≤ q₁) (hq12 : q₁ ≤ q₂) (hq23 : q₂ < q₃) (hq34 : q₃ ≤ q₄)
    (bits : ℕ → Bool) :
    P {ω | GoodPath (fun t => W t ω) ∧
      ∀ k : ℕ,
        (recSeqTop (fun t => W t ω)
          (argmaxIcc (fun t => W t ω) (Real.toNNReal q₁) (Real.toNNReal q₂))
          (argmaxIcc (fun t => W t ω) (Real.toNNReal q₃) (Real.toNNReal q₄)) k).bit = bits k} = 0 := by
  let r₁ := Real.toNNReal q₁
  let r₂ := Real.toNNReal q₂
  let r₃ := Real.toNNReal q₃
  let r₄ := Real.toNNReal q₄
  have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1
  have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans hq1_r (by exact_mod_cast hq12)
  have hq3_r : (0 : ℝ) ≤ (q₃ : ℝ) := le_trans hq2_r (by exact_mod_cast le_of_lt hq23)
  have hq4_r : (0 : ℝ) ≤ (q₄ : ℝ) := le_trans hq3_r (by exact_mod_cast hq34)
  have hr12 : r₁ ≤ r₂ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r, Real.coe_toNNReal _ hq2_r]
    exact_mod_cast hq12
  have hr23 : r₂ < r₃ := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq2_r, Real.coe_toNNReal _ hq3_r]
    exact_mod_cast hq23
  have hr34 : r₃ ≤ r₄ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq3_r, Real.coe_toNNReal _ hq4_r]
    exact_mod_cast hq34
  let a₀ : Ω → ℝ≥0 := fun ω => argmaxIcc (fun t => W t ω) r₁ r₂
  let b₀ : Ω → ℝ≥0 := fun ω => argmaxIcc (fun t => W t ω) r₃ r₄
  have ha₀_lt_b₀ : ∀ ω, a₀ ω < b₀ ω := fun ω =>
    lt_of_le_of_lt (argmaxIcc_mem (hW.2.2.1 ω) hr12).1.2
      (lt_of_lt_of_le hr23 (argmaxIcc_mem (hW.2.2.1 ω) hr34).1.1)
  have hb₀_le_r4 : ∀ ω, b₀ ω ≤ r₄ := fun ω => (argmaxIcc_mem (hW.2.2.1 ω) hr34).1.2
  have ha₀_meas : Measurable[filt W r₄] a₀ :=
    (measurable_argmaxIcc_filt hW.2.2.1 hr12).mono (filt_mono W (le_trans (le_of_lt hr23) hr34)) le_rfl
  have hb₀_meas : Measurable[filt W r₄] b₀ := measurable_argmaxIcc_filt hW.2.2.1 hr34
  have hadapt := recSeqTop_adapted hW.2.2.1 ha₀_meas hb₀_meas (fun ω => le_of_lt (ha₀_lt_b₀ ω)) hb₀_le_r4
  -- Obtain a measurable null superset of {¬ GoodPath (W · ω)}
  obtain ⟨GoodSet, hGood_sub, hGood_meas, hGood_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (ae_goodPath hW h0))
  -- Wait: GoodSet is a measurable superset of {¬ GoodPath}, so GoodSetᶜ ⊆ {GoodPath}!
  -- Wait: for every ω with GoodPath (W · ω), ∃ K, r₄ ≤ (recSeq ... K).τ
  have hcover : {ω | GoodPath (fun t => W t ω) ∧
      ∀ k : ℕ, (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit = bits k} ⊆
      ⋃ K : ℕ, {ω | GoodPath (fun t => W t ω) ∧ (r₄ : ℝ≥0∞) ≤ (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) K).τ ∧
        ∀ k : ℕ, (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit = bits k} := by
    rintro ω ⟨hgood, hbits⟩
    obtain ⟨K, hK⟩ := recSeq_tau_escapes hgood (ha₀_lt_b₀ ω) r₄
    refine mem_iUnion.mpr ⟨K, hgood, ?_, hbits⟩
    rw [(recSeqTop_eq_recSeq hgood (ha₀_lt_b₀ ω) K).2.2.2.1]
    exact ENNReal.coe_le_coe.mpr hK
  refine measure_mono_null hcover (measure_iUnion_null fun K => ?_)
  -- Fix K : ℕ and show geometric decay!
  let st : ℕ → Ω → RecStateTop := fun k ω => recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k
  let A : ℕ → Set Ω := fun N =>
    {ω | (r₄ : ℝ≥0∞) ≤ (st K ω).τ ∧ (st (K + N) ω).τ ≠ ⊤ ∧
      ∀ j ≤ N, (st (K + j) ω).m < (st (K + j) ω).M ∧ (st (K + j) ω).bit = bits (K + j)}
  -- Get uniform tube constant across all 4 slope profiles
  obtain ⟨c1, hc1_pos, hc1_lb⟩ := brownian_tube_pos slopesFalse (by norm_num : (0 : ℝ) < 0.08)
  obtain ⟨c2, hc2_pos, hc2_lb⟩ := brownian_tube_pos slopesTrue (by norm_num : (0 : ℝ) < 0.08)
  obtain ⟨c3, hc3_pos, hc3_lb⟩ := brownian_tube_pos (negSlopes slopesFalse) (by norm_num : (0 : ℝ) < 0.08)
  obtain ⟨c4, hc4_pos, hc4_lb⟩ := brownian_tube_pos (negSlopes slopesTrue) (by norm_num : (0 : ℝ) < 0.08)
  -- Pick the right slopes at each step N to flip the next bit!
  let chooseSlopes : Bool → Bool → Fin 4 → ℝ := fun cur nxt =>
    match cur, nxt with
    | true, true => slopesFalse
    | true, false => slopesTrue
    | false, true => negSlopes slopesTrue
    | false, false => negSlopes slopesFalse
  -- Show A N is adapted to (st (K + N)).τ after r₄
  have hA_meas : ∀ N (t : ℝ≥0), r₄ ≤ t →
      MeasurableSet[filt W t] (A N ∩ {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)}) := by
    intro N t hqt
    have hτN := (hadapt (K + N)).1
    have hge_r4 : MeasurableSet[filt W t] {ω | (r₄ : ℝ≥0∞) ≤ (st K ω).τ} := by
      have : {ω | (r₄ : ℝ≥0∞) ≤ (st K ω).τ} = {ω | (st K ω).τ < (r₄ : ℝ≥0∞)}ᶜ := by
        ext ω; simp [not_lt]
      rw [this]; exact (stoppingAfter_lt (hadapt K).1 hqt hqt).compl
    have hall_m : MeasurableSet[filt W t]
        ((⋂ j : Fin (N + 1), {ω | (st (K + j.1) ω).m < (st (K + j.1) ω).M ∧
            (st (K + j.1) ω).bit = bits (K + j.1)}) ∩
         {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)}) := by
      have heq : (⋂ j : Fin (N + 1), {ω | (st (K + j.1) ω).m < (st (K + j.1) ω).M ∧
            (st (K + j.1) ω).bit = bits (K + j.1)}) ∩
          {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)} =
          ⋂ j : Fin (N + 1),
            (({ω | (st (K + j.1) ω).m < (st (K + j.1) ω).M} ∩ {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)}) ∩
             ({ω | (st (K + j.1) ω).bit ∈ ({bits (K + j.1)} : Set Bool)} ∩
              {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)})) := by
        ext ω; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩ j; exact ⟨⟨(h1 j).1, h2⟩, ⟨(h1 j).2, h2⟩⟩
        · intro h; exact ⟨fun j => ⟨(h j).1.1, (h j).2.1⟩, (h ⟨0, Nat.zero_lt_succ N⟩).1.2⟩
      rw [heq]
      refine MeasurableSet.iInter fun j => ?_
      have hle_j : ∀ ω, (st (K + j.1) ω).τ ≤ (st (K + N) ω).τ := fun ω =>
        recSeqTop_tau_mono (fun t => W t ω) (a₀ ω) (b₀ ω) (by omega)
      have hmj := measurableAfter_mono hτN hle_j (hadapt (K + j.1)).2.1
      have hMj := measurableAfter_mono hτN hle_j (hadapt (K + j.1)).2.2.1
      have hm1 := measurable_real_of_measurableAfter hτN hmj hqt
      have hM1 := measurable_real_of_measurableAfter hτN hMj hqt
      have hlt_m : MeasurableSet[filt W t]
          ({ω | (st (K + j.1) ω).m < (st (K + j.1) ω).M} ∩ {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)}) := by
        have h1 : {ω | (st (K + j.1) ω).m < (st (K + j.1) ω).M} ∩ {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)} =
            {ω | (if (st (K + N) ω).τ ≤ (t : ℝ≥0∞) then (st (K + j.1) ω).m else 0) <
                 (if (st (K + N) ω).τ ≤ (t : ℝ≥0∞) then (st (K + j.1) ω).M else 0)} ∩
            {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)} := by
          ext ω; simp only [mem_inter_iff, mem_ofPred_eq]
          by_cases h : (st (K + N) ω).τ ≤ (t : ℝ≥0∞) <;> simp [h]
        rw [h1]; exact (measurableSet_lt hm1 hM1).inter (hτN t hqt t le_rfl)
      exact hlt_m.inter ((measurableAfter_mono hτN hle_j (hadapt (K + j.1)).2.2.2) t hqt _ trivial)
    have heq_A : A N ∩ {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)} =
        {ω | (r₄ : ℝ≥0∞) ≤ (st K ω).τ} ∩
        ((⋂ j : Fin (N + 1), {ω | (st (K + j.1) ω).m < (st (K + j.1) ω).M ∧
            (st (K + j.1) ω).bit = bits (K + j.1)}) ∩
         {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)}) := by
      ext ω; simp only [A, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      constructor
      · rintro ⟨⟨h1, _, h3⟩, ht⟩
        exact ⟨h1, fun j => h3 j.1 (Nat.le_of_lt_succ j.2), ht⟩
      · rintro ⟨h1, h3, ht⟩
        exact ⟨⟨h1, ne_top_of_le_ne_top ENNReal.coe_ne_top ht,
          fun j hj => h3 ⟨j, Nat.lt_succ_of_le hj⟩⟩, ht⟩
    rw [heq_A]
    exact hge_r4.inter hall_m
  have hA_meas_full : ∀ N : ℕ, MeasurableSet (A N) := by
    intro N
    have heq : A N = ⋃ n : ℕ, (A N ∩ {ω | (st (K + N) ω).τ ≤ ((r₄ + n : ℝ≥0) : ℝ≥0∞)}) := by
      ext ω; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hA
        have hfin : (st (K + N) ω).τ ≠ ⊤ := hA.2.1
        obtain ⟨n, hn⟩ := exists_nat_gt ((st (K + N) ω).τ.toNNReal : ℝ)
        refine ⟨n, hA, ?_⟩
        rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
          NNReal.coe_add, NNReal.coe_natCast]
        linarith [r₄.2]
      · rintro ⟨_, hA, _⟩; exact hA
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      filt_le hW (r₄ + n) _ (hA_meas N (r₄ + n) (le_add_right le_rfl))
  -- Uniform positive contraction factor across all 4 slope profiles
  let c_min : ℝ≥0∞ := min (min c1 c2) (min c3 c4)
  have hc_min_pos : 0 < c_min := lt_min (lt_min hc1_pos hc2_pos) (lt_min hc3_pos hc4_pos)
  have hc_min_le1 : c_min ≤ 1 := by
    refine le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) ?_
    exact le_trans (hc1_lb hW h0) prob_le_one
  have hc_min_ne_top : c_min ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc_min_le1
  have hc_min_real_pos : 0 < c_min.toReal := ENNReal.toReal_pos (ne_of_gt hc_min_pos) hc_min_ne_top
  have hc_min_real_le1 : c_min.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hc_min_le1
    simpa using this
  let ρ : ℝ := 1 - c_min.toReal
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  have hstep_decay : ∀ N : ℕ, (P (A (N + 1))).toReal ≤ ρ * (P (A N)).toReal := by
    intro N
    let sl : Fin 4 → ℝ := chooseSlopes (bits (K + N)) (bits (K + (N + 1)))
    have hsl_lb : ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {W' : ℝ≥0 → Ω' → ℝ}, IsBM P' W' → (∀ ω, W' 0 ω = 0) →
        c_min ≤ P' {ω | ∀ t : ℝ≥0, t ≤ 4 → |W' t ω - pwLinear4 sl (t : ℝ)| < 0.08} := by
      intro Ω' _ P' _ W' hW' h0'
      dsimp [sl, chooseSlopes]
      cases bits (K + N) <;> cases bits (K + (N + 1))
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (hc3_lb hW' h0')
      · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (hc4_lb hW' h0')
      · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (hc2_lb hW' h0')
      · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (hc1_lb hW' h0')
    let HN : Ω → ℝ := fun ω => (st (K + N) ω).M - (st (K + N) ω).m
    have hHN_meas : MeasurableAfter W r₄ (fun ω => (st (K + N) ω).τ) HN := by
      intro t hqt s hs
      have hm1 := measurable_real_of_measurableAfter (hadapt (K + N)).1 (hadapt (K + N)).2.1 hqt
      have hM1 := measurable_real_of_measurableAfter (hadapt (K + N)).1 (hadapt (K + N)).2.2.1 hqt
      have heq : {ω | HN ω ∈ s} ∩ {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)} =
          ((fun ω => (if (st (K + N) ω).τ ≤ (t : ℝ≥0∞) then (st (K + N) ω).M else 0) -
                     (if (st (K + N) ω).τ ≤ (t : ℝ≥0∞) then (st (K + N) ω).m else 0)) ⁻¹' s) ∩
          {ω | (st (K + N) ω).τ ≤ (t : ℝ≥0∞)} := by
        ext ω; simp only [HN, mem_inter_iff, mem_ofPred_eq, mem_preimage]
        by_cases h : (st (K + N) ω).τ ≤ (t : ℝ≥0∞) <;> simp [h]
      rw [heq]
      exact (hs.preimage (hM1.sub hm1)).inter ((hadapt (K + N)).1 t hqt t le_rfl)
    have hA_ge : ∀ ω ∈ A N, (r₄ : ℝ≥0∞) ≤ (st (K + N) ω).τ := fun ω hω =>
      le_trans hω.1 (recSeqTop_tau_mono (fun t => W t ω) (a₀ ω) (b₀ ω) (Nat.le_add_right K N))
    have htube_lb := strong_markov_tube_lb hW h0 (hadapt (K + N)).1 (hA_meas N) hA_ge
      (fun ω hω => hω.2.1) hHN_meas (fun ω hω => sub_pos.mpr (hω.2.2 N le_rfl).1) sl hsl_lb
    let TubeN : Set Ω := A N ∩ {ω | ∀ s : ℝ≥0, s ≤ 4 →
      |(HN ω)⁻¹ * (W ((st (K + N) ω).τ.toNNReal + ⟨(HN ω) ^ 2, sq_nonneg _⟩ * s) ω -
          W (st (K + N) ω).τ.toNNReal ω) - pwLinear4 sl (s : ℝ)| < 0.1}
    have hA_sub : A (N + 1) ⊆ A N := by
      rintro ω ⟨h1, h2, h3⟩
      have hle_N : (st (K + N) ω).τ ≤ (st (K + (N + 1)) ω).τ :=
        recSeqTop_tau_mono (fun t => W t ω) (a₀ ω) (b₀ ω) (by omega)
      exact ⟨h1, ne_top_of_le_ne_top h2 hle_N, fun j hj => h3 j (Nat.le_succ_of_le hj)⟩
    have hdisj : Disjoint (A (N + 1)) (TubeN ∩ GoodSetᶜ) := by
      rw [Set.disjoint_left]
      rintro ω hA1 ⟨⟨hAN, hT⟩, hGoodC⟩
      have hgood : GoodPath (fun t => W t ω) := by
        by_contra hnot; exact hGoodC (hGood_sub hnot)
      have heqN := recSeqTop_eq_recSeq hgood (ha₀_lt_b₀ ω) (K + N)
      have heqN1 := recSeqTop_eq_recSeq hgood (ha₀_lt_b₀ ω) (K + (N + 1))
      have hvalN := recSeq_val_at_tau hgood (ha₀_lt_b₀ ω) (K + N)
      have hinvN := recSeq_invariants hgood (ha₀_lt_b₀ ω) (K + N)
      set stN := recSeq (fun t => W t ω) (a₀ ω) (b₀ ω) (K + N)
      have hcur : stN.bit = bits (K + N) := by
        rw [← heqN.2.2.2.2]; exact (hAN.2.2 N le_rfl).2
      have hnxt : (nextState (fun t => W t ω) stN).bit = bits (K + (N + 1)) := by
        have hstep_eq : K + (N + 1) = (K + N) + 1 := by omega
        have h1 := (hA1.2.2 (N + 1) le_rfl).2
        rw [heqN1.2.2.2.2, hstep_eq] at h1
        exact h1
      have htube_st : ∀ s : ℝ≥0, s ≤ 4 →
          |(stN.M - stN.m)⁻¹ * (W (stN.τ + ⟨(stN.M - stN.m) ^ 2, sq_nonneg _⟩ * s) ω - W stN.τ ω) -
            pwLinear4 sl (s : ℝ)| < 0.1 := by
        intro s hs
        have h1 := hT s hs
        have hHN_eq : HN ω = stN.M - stN.m := by dsimp [HN, st]; rw [heqN.2.1, heqN.2.2.1]
        have hτ_eq : (st (K + N) ω).τ.toNNReal = stN.τ := by
          dsimp [st]; rw [heqN.2.2.2.1, ENNReal.toNNReal_coe]
        rwa [hHN_eq, hτ_eq] at h1
      dsimp [sl, chooseSlopes] at htube_st
      cases hbc : bits (K + N) <;> cases hbn : bits (K + (N + 1))
      · rw [hbc, hbn] at htube_st; rw [hbc] at hcur; rw [hbn] at hnxt
        have hres := tube_forces_bit_true_of_false hgood stN hcur (hvalN.2 hcur) hinvN.2.2.1 htube_st
        rw [hnxt] at hres; exact Bool.false_ne_true hres
      · rw [hbc, hbn] at htube_st; rw [hbc] at hcur; rw [hbn] at hnxt
        have hres := tube_forces_bit_false_of_false hgood stN hcur (hvalN.2 hcur) hinvN.2.2.1 htube_st
        rw [hnxt] at hres; exact Bool.false_ne_true hres.symm
      · rw [hbc, hbn] at htube_st; rw [hbc] at hcur; rw [hbn] at hnxt
        have hres := tube_forces_bit_true_of_true hgood.cont stN hcur (hvalN.1 hcur) hinvN.2.2.1 htube_st
        rw [hnxt] at hres; exact Bool.false_ne_true hres
      · rw [hbc, hbn] at htube_st; rw [hbc] at hcur; rw [hbn] at hnxt
        have hres := tube_forces_bit_false_of_true hgood.cont stN hcur (hvalN.1 hcur) hinvN.2.2.1 htube_st
        rw [hnxt] at hres; exact Bool.false_ne_true hres.symm
    have hsum_le : P (A (N + 1)) + c_min * P (A N) ≤ P (A N) := by
      have hsub_union : A (N + 1) ∪ (TubeN ∩ GoodSetᶜ) ⊆ A N :=
        union_subset hA_sub (inter_subset_left.trans inter_subset_left)
      have h1 : P (A (N + 1)) + P (TubeN ∩ GoodSetᶜ) ≤ P (A N) := by
        rw [← measure_union' hdisj (hA_meas_full (N + 1))]
        exact measure_mono hsub_union
      have h2 : c_min * P (A N) ≤ P (TubeN ∩ GoodSetᶜ) := by
        have hdiff : P TubeN ≤ P (TubeN ∩ GoodSetᶜ) + P GoodSet := by
          calc P TubeN ≤ P ((TubeN ∩ GoodSetᶜ) ∪ GoodSet) := measure_mono fun ω hω => by
                by_cases hg : ω ∈ GoodSet; exact Or.inr hg; exact Or.inl ⟨hω, hg⟩
            _ ≤ P (TubeN ∩ GoodSetᶜ) + P GoodSet := measure_union_le _ _
        rw [hGood_null, add_zero] at hdiff
        exact le_trans htube_lb hdiff
      exact le_trans (add_le_add le_rfl h2) h1
    have hAN_fin : P (A N) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    have hAN1_fin : P (A (N + 1)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    have hmul_fin : c_min * P (A N) ≠ ⊤ := ENNReal.mul_ne_top hc_min_ne_top hAN_fin
    have hreal := ENNReal.toReal_mono hAN_fin hsum_le
    rw [ENNReal.toReal_add hAN1_fin hmul_fin, ENNReal.toReal_mul] at hreal
    dsimp [ρ]; linarith
  -- Iterate geometric decay: (P (A N)).toReal ≤ ρ ^ N
  have hgeom : ∀ N : ℕ, (P (A N)).toReal ≤ ρ ^ N := by
    intro N
    induction N with
    | zero =>
      simp only [pow_zero]
      have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := A 0))
      simpa using this
    | succ N ih =>
      calc (P (A (N + 1))).toReal ≤ ρ * (P (A N)).toReal := hstep_decay N
        _ ≤ ρ * ρ ^ N := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (N + 1) := by ring
  -- Conclude P (⋂ N, A N) = 0, and our target event is contained in ⋂ N, A N!
  have htarget_sub : {ω | GoodPath (fun t => W t ω) ∧
      (r₄ : ℝ≥0∞) ≤ (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) K).τ ∧
      ∀ k : ℕ, (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit = bits k} ⊆ ⋂ N : ℕ, A N := by
    rintro ω ⟨hgood, hK_ge, hbits⟩
    rw [mem_iInter]
    intro N
    have heqN := recSeqTop_eq_recSeq hgood (ha₀_lt_b₀ ω) (K + N)
    refine ⟨hK_ge, by dsimp [st]; rw [heqN.2.2.2.1]; exact ENNReal.coe_ne_top, fun j _ => ?_⟩
    have heqj := recSeqTop_eq_recSeq hgood (ha₀_lt_b₀ ω) (K + j)
    have hinvj := recSeq_invariants hgood (ha₀_lt_b₀ ω) (K + j)
    exact ⟨by dsimp [st]; rw [heqj.2.1, heqj.2.2.1]; exact hinvj.2.2.1, hbits (K + j)⟩
  refine measure_mono_null htarget_sub (eq_zero_of_le_ofReal fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hρ_lt1
  have hle1 : P (⋂ M : ℕ, A M) ≤ P (A N) := measure_mono (iInter_subset A N)
  have hle2 : P (A N) = ENNReal.ofReal (P (A N)).toReal :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)).symm
  rw [hle2] at hle1
  exact le_trans hle1 (ENNReal.ofReal_le_ofReal (le_trans (hgeom N) (le_of_lt hN)))

/-- Helper: `ω ↦ (recSeqTop (W · ω) a₀ b₀ k).bit` is `mΩ`-measurable (for `IsBM P W`). -/
lemma measurable_recSeqTop_bit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) {q₁ q₂ q₃ q₄ : ℚ}
    (hq1 : (0 : ℚ) ≤ q₁) (hq12 : q₁ ≤ q₂) (hq23 : q₂ < q₃) (hq34 : q₃ ≤ q₄) (k : ℕ) :
    Measurable (fun ω =>
      (recSeqTop (fun t => W t ω)
        (argmaxIcc (fun t => W t ω) (Real.toNNReal q₁) (Real.toNNReal q₂))
        (argmaxIcc (fun t => W t ω) (Real.toNNReal q₃) (Real.toNNReal q₄)) k).bit) := by
  let r₁ := Real.toNNReal q₁
  let r₂ := Real.toNNReal q₂
  let r₃ := Real.toNNReal q₃
  let r₄ := Real.toNNReal q₄
  have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1
  have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans hq1_r (by exact_mod_cast hq12)
  have hq3_r : (0 : ℝ) ≤ (q₃ : ℝ) := le_trans hq2_r (by exact_mod_cast le_of_lt hq23)
  have hq4_r : (0 : ℝ) ≤ (q₄ : ℝ) := le_trans hq3_r (by exact_mod_cast hq34)
  have hr12 : r₁ ≤ r₂ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r, Real.coe_toNNReal _ hq2_r]
    exact_mod_cast hq12
  have hr23 : r₂ < r₃ := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq2_r, Real.coe_toNNReal _ hq3_r]
    exact_mod_cast hq23
  have hr34 : r₃ ≤ r₄ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq3_r, Real.coe_toNNReal _ hq4_r]
    exact_mod_cast hq34
  let a₀ : Ω → ℝ≥0 := fun ω => argmaxIcc (fun t => W t ω) r₁ r₂
  let b₀ : Ω → ℝ≥0 := fun ω => argmaxIcc (fun t => W t ω) r₃ r₄
  have ha₀_le_b₀ : ∀ ω, a₀ ω ≤ b₀ ω := fun ω =>
    le_trans (argmaxIcc_mem (hW.2.2.1 ω) hr12).1.2
      (le_trans (le_of_lt hr23) (argmaxIcc_mem (hW.2.2.1 ω) hr34).1.1)
  have hb₀_le_r4 : ∀ ω, b₀ ω ≤ r₄ := fun ω => (argmaxIcc_mem (hW.2.2.1 ω) hr34).1.2
  have ha₀_meas : Measurable[filt W r₄] a₀ :=
    (measurable_argmaxIcc_filt hW.2.2.1 hr12).mono (filt_mono W (le_trans (le_of_lt hr23) hr34)) le_rfl
  have hb₀_meas : Measurable[filt W r₄] b₀ := measurable_argmaxIcc_filt hW.2.2.1 hr34
  have hadapt := recSeqTop_adapted hW.2.2.1 ha₀_meas hb₀_meas ha₀_le_b₀ hb₀_le_r4 k
  -- On {τ = ⊤}, bit = false! So {bit = true} = ⋃ n : ℕ, ({bit = true} ∩ {τ ≤ r₄ + n})!
  have htrue : MeasurableSet {ω | (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit = true} := by
    have heq : {ω | (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit = true} =
        ⋃ n : ℕ, ({ω | (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit = true} ∩
          {ω | (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).τ ≤ ((r₄ + n : ℝ≥0) : ℝ≥0∞)}) := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro hbt
        have hne : (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).τ ≠ ⊤ := by
          intro htop
          cases k with
          | zero =>
            dsimp [recSeqTop, initStateTop] at hbt htop
            simp [htop] at hbt
          | succ k =>
            dsimp [recSeqTop, nextStateTop] at hbt htop
            split_ifs at hbt htop <;> simp_all
        obtain ⟨n, hn⟩ := exists_nat_gt ((recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).τ.toNNReal : ℝ)
        refine ⟨n, hbt, ?_⟩
        rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
          NNReal.coe_add, NNReal.coe_natCast]
        linarith [r₄.2]
      · rintro ⟨_, hbt, _⟩; exact hbt
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      filt_le hW (r₄ + n) _ (hadapt.2.2.2 (r₄ + n) (le_add_right le_rfl) {true} trivial)
  classical
  intro s _
  have hdecomp : (fun ω => (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit) ⁻¹' s =
      (if true ∈ s then {ω | (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit = true} else ∅) ∪
      (if false ∈ s then {ω | (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit = true}ᶜ else ∅) := by
    ext ω; simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_compl_iff]
    by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;>
      simp only [h1, h2, ↓reduceIte, mem_empty_iff_false, or_false, false_or]
    · cases h : (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit <;> simp [h, h1, h2]
    · cases h : (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit <;> simp [h, h1, h2]
    · cases h : (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit <;> simp [h, h1, h2]
    · cases h : (recSeqTop (fun t => W t ω) (a₀ ω) (b₀ ω) k).bit <;> simp [h, h1, h2]
  rw [hdecomp]
  refine MeasurableSet.union ?_ ?_
  · split_ifs; exact htrue; exact MeasurableSet.empty
  · split_ifs; exact htrue.compl; exact MeasurableSet.empty

/-- Main probabilistic theorem: for any `IsBM P W` with `W 0 = 0` everywhere, almost no pair
`(ω₁, ω₂)` admits a continuous level-set reduction. -/
lemma ae_no_continuous_reduction_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBM P W) (h0 : ∀ ω, W 0 ω = 0) :
    ∀ᵐ p ∂(P.prod P),
      ¬ ∃ f : ℝ≥0 → ℝ≥0, Continuous f ∧
        ∀ t s : ℝ≥0, (W t p.1 = W s p.1 ↔ W (f t) p.2 = W (f s) p.2) := by
  -- Measurable null superset of bad single paths
  obtain ⟨Bad1, hBad1_sub, hBad1_meas, hBad1_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (ae_goodPath_both hW h0))
  let Good1 : Set Ω := Bad1ᶜ
  have hGood1_meas : MeasurableSet Good1 := hBad1_meas.compl
  have hGood1_good : ∀ ω ∈ Good1, GoodPath (fun t => W t ω) ∧ GoodPath (fun t => -W t ω) := by
    intro ω hω; by_contra hnot; exact hω (hBad1_sub hnot)
  -- Index type for valid 4-tuples of rationals 0 ≤ q₁ < q₂ < q₃ < q₄
  let Q4 := {q : ℚ × ℚ × ℚ × ℚ // (0 : ℚ) ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2}
  let Wflip : Bool → ℝ≥0 → Ω → ℝ := fun fl t ω => if fl then -W t ω else W t ω
  let bitOf : Bool → Q4 → ℕ → Ω → Bool := fun fl q k ω =>
    (recSeqTop (fun t => Wflip fl t ω)
      (argmaxIcc (fun t => Wflip fl t ω) (Real.toNNReal q.1.1) (Real.toNNReal q.1.2.1))
      (argmaxIcc (fun t => Wflip fl t ω) (Real.toNNReal q.1.2.2.1) (Real.toNNReal q.1.2.2.2)) k).bit
  let MatchSet : Bool × Q4 × Q4 → Set (Ω × Ω) := fun ⟨fl, p, q⟩ =>
    (Good1 ×ˢ Good1) ∩ ⋂ k : ℕ, {x : Ω × Ω | bitOf false p k x.1 = bitOf fl q k x.2}
  -- Each MatchSet is measurable and has (P.prod P)-measure 0 by Fubini!
  have hMatch_zero : ∀ idx : Bool × Q4 × Q4, (P.prod P) (MatchSet idx) = 0 := by
    rintro ⟨fl, p, q⟩
    have hWfl : IsBM P (Wflip fl) := by
      cases fl
      · simpa [Wflip] using hW
      · simpa [Wflip] using isBM_neg hW
    have h0fl : ∀ ω, Wflip fl 0 ω = 0 := by
      intro ω; cases fl <;> simp [Wflip, h0 ω]
    have hm1 : ∀ k, Measurable (bitOf false p k) := fun k => by
      simpa [bitOf, Wflip] using measurable_recSeqTop_bit hW p.2.1 (le_of_lt p.2.2.1) p.2.2.2.1 (le_of_lt p.2.2.2.2) k
    have hm2 : ∀ k, Measurable (bitOf fl q k) := fun k => by
      simpa [bitOf] using measurable_recSeqTop_bit hWfl q.2.1 (le_of_lt q.2.2.1) q.2.2.2.1 (le_of_lt q.2.2.2.2) k
    have hMatch_meas : MeasurableSet (MatchSet (fl, p, q)) := by
      refine (hGood1_meas.prod hGood1_meas).inter (MeasurableSet.iInter fun k => ?_)
      exact measurableSet_eq_fun ((hm1 k).comp measurable_fst) ((hm2 k).comp measurable_snd)
    rw [Measure.prod_apply hMatch_meas]
    have hslice_zero : ∀ ω₁ : Ω, P (Prod.mk ω₁ ⁻¹' MatchSet (fl, p, q)) = 0 := by
      intro ω₁
      have hsub : Prod.mk ω₁ ⁻¹' MatchSet (fl, p, q) ⊆
          {ω₂ | GoodPath (fun t => Wflip fl t ω₂) ∧
            ∀ k : ℕ, bitOf fl q k ω₂ = bitOf false p k ω₁} := by
        intro ω₂ hω₂
        simp only [MatchSet, mem_preimage, mem_inter_iff, mem_prod, mem_iInter, mem_ofPred_eq] at hω₂
        refine ⟨?_, fun k => (hω₂.2 k).symm⟩
        cases fl
        · simpa [Wflip] using (hGood1_good ω₂ hω₂.1.2).1
        · simpa [Wflip] using (hGood1_good ω₂ hω₂.1.2).2
      exact measure_mono_null hsub
        (prob_bit_match_eq_zero hWfl h0fl q.2.1 (le_of_lt q.2.2.1) q.2.2.2.1 (le_of_lt q.2.2.2.2)
          (fun k => bitOf false p k ω₁))
    simp [hslice_zero]
  -- Show the bad pairs with a continuous reduction are covered by (Good1 ×ˢ Good1)ᶜ ∪ ⋃ idx, MatchSet idx!
  have hbad_pair_null : (P.prod P) ((Good1 ×ˢ Good1)ᶜ) = 0 := by
    have hsub : (Good1 ×ˢ Good1)ᶜ ⊆ (Bad1 ×ˢ univ) ∪ (univ ×ˢ Bad1) := by
      rintro ⟨ω₁, ω₂⟩ hmem
      by_cases h1 : ω₁ ∈ Bad1
      · exact Or.inl ⟨h1, trivial⟩
      · right; refine ⟨trivial, ?_⟩
        by_contra h2; exact hmem ⟨h1, h2⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hBad1_null, zero_mul]
    · rw [Measure.prod_prod, hBad1_null, mul_zero]
  have hcover : {x : Ω × Ω | ∃ f : ℝ≥0 → ℝ≥0, Continuous f ∧
      ∀ t s : ℝ≥0, (W t x.1 = W s x.1 ↔ W (f t) x.2 = W (f s) x.2)} ⊆
      (Good1 ×ˢ Good1)ᶜ ∪ ⋃ idx : Bool × Q4 × Q4, MatchSet idx := by
    rintro ⟨ω₁, ω₂⟩ ⟨f, hf_cont, hred⟩
    by_cases hG : (ω₁, ω₂) ∈ Good1 ×ˢ Good1
    · right
      have hg₁ : GoodPath (fun t => W t ω₁) := (hGood1_good ω₁ hG.1).1
      have hg₂ : GoodPath (fun t => W t ω₂) := (hGood1_good ω₂ hG.2).1
      have hg₂_neg : GoodPath (fun t => -W t ω₂) := (hGood1_good ω₂ hG.2).2
      obtain ⟨fl, φ, hf_mono, hf_top, hφ_mono, _, hconj⟩ :=
        exists_strictMono_conj hg₁ hg₂ hg₂_neg hf_cont hred
      have hg₂' : GoodPath (fun t => Wflip fl t ω₂) := by
        cases fl
        · simpa [Wflip] using hg₂
        · simpa [Wflip] using hg₂_neg
      have hconj' : ∀ t : ℝ≥0, Wflip fl (f t) ω₂ = φ (W t ω₁) := by
        intro t; cases fl <;> simpa [Wflip] using hconj t
      -- Pick interior local maxima s₁ ∈ (0, 1) and s₂ ∈ (1, 2) of W · ω₁
      obtain ⟨u₁, s₁, v₁, hu1_0, hu1_s1, hs1_v1, hv1_1, hmax1⟩ :=
        hg₁.denseMax 0 1 zero_lt_one
      obtain ⟨u₂, s₂, v₂, hu2_1, hu2_s2, hs2_v2, hv2_2, hmax2⟩ :=
        hg₁.denseMax 1 2 (by norm_num)
      -- Pick rationals p₁ < s₁ < p₂ in (u₁, v₁) and p₃ < s₂ < p₄ in (u₂, v₂)
      obtain ⟨p₁, hp1_lo, hp1_hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hu1_s1)
      obtain ⟨p₂, hp2_lo, hp2_hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hs1_v1)
      obtain ⟨p₃, hp3_lo, hp3_hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hu2_s2)
      obtain ⟨p₄, hp4_lo, hp4_hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hs2_v2)
      have hp1_r : (0 : ℝ) ≤ (p₁ : ℝ) := le_trans u₁.2 (le_of_lt hp1_lo)
      have hp2_r : (0 : ℝ) ≤ (p₂ : ℝ) := le_trans s₁.2 (le_of_lt hp2_lo)
      have hp3_r : (0 : ℝ) ≤ (p₃ : ℝ) := le_trans u₂.2 (le_of_lt hp3_lo)
      have hp4_r : (0 : ℝ) ≤ (p₄ : ℝ) := le_trans s₂.2 (le_of_lt hp4_lo)
      have hp_valid : (0 : ℚ) ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ := by
        refine ⟨by exact_mod_cast hp1_r, by exact_mod_cast lt_trans hp1_hi hp2_lo, ?_,
          by exact_mod_cast lt_trans hp3_hi hp4_lo⟩
        have h1 : (v₁ : ℝ) ≤ (u₂ : ℝ) := NNReal.coe_le_coe.mpr (le_trans hv1_1 hu2_1)
        exact_mod_cast lt_trans hp2_hi (lt_of_le_of_lt h1 hp3_lo)
      let pQ : Q4 := ⟨(p₁, p₂, p₃, p₄), hp_valid⟩
      -- Pick rationals q₁ < f s₁ < q₂ in (f u₁, f v₁) and q₃ < f s₂ < q₄ in (f u₂, f v₂)
      obtain ⟨q₁, hq1_lo, hq1_hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (hf_mono hu1_s1))
      obtain ⟨q₂, hq2_lo, hq2_hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (hf_mono hs1_v1))
      obtain ⟨q₃, hq3_lo, hq3_hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (hf_mono hu2_s2))
      obtain ⟨q₄, hq4_lo, hq4_hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (hf_mono hs2_v2))
      have hq1_r : (0 : ℝ) ≤ (q₁ : ℝ) := le_trans (f u₁).2 (le_of_lt hq1_lo)
      have hq2_r : (0 : ℝ) ≤ (q₂ : ℝ) := le_trans (f s₁).2 (le_of_lt hq2_lo)
      have hq3_r : (0 : ℝ) ≤ (q₃ : ℝ) := le_trans (f u₂).2 (le_of_lt hq3_lo)
      have hq4_r : (0 : ℝ) ≤ (q₄ : ℝ) := le_trans (f s₂).2 (le_of_lt hq4_lo)
      have hq_valid : (0 : ℚ) ≤ q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ := by
        refine ⟨by exact_mod_cast hq1_r, by exact_mod_cast lt_trans hq1_hi hq2_lo, ?_,
          by exact_mod_cast lt_trans hq3_hi hq4_lo⟩
        have h1 : (f v₁ : ℝ) ≤ (f u₂ : ℝ) :=
          NNReal.coe_le_coe.mpr (hf_mono.monotone (le_trans hv1_1 hu2_1))
        exact_mod_cast lt_trans hq2_hi (lt_of_le_of_lt h1 hq3_lo)
      let qQ : Q4 := ⟨(q₁, q₂, q₃, q₄), hq_valid⟩
      -- Show argmaxIcc on pQ equals s₁, s₂ and argmaxIcc on qQ equals f s₁, f s₂!
      have hs1_eq : argmaxIcc (fun t => W t ω₁) (Real.toNNReal p₁) (Real.toNNReal p₂) = s₁ := by
        apply argmaxIcc_eq_of_goodPath_max hg₁ hp_valid.1 hp_valid.2.1
        · constructor
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp1_r]; exact le_of_lt hp1_hi
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp2_r]; exact le_of_lt hp2_lo
        · intro s hs
          refine hmax1 s ⟨le_trans ?_ hs.1, le_trans hs.2 ?_⟩
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp1_r]; exact le_of_lt hp1_lo
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp2_r]; exact le_of_lt hp2_hi
      have hs2_eq : argmaxIcc (fun t => W t ω₁) (Real.toNNReal p₃) (Real.toNNReal p₄) = s₂ := by
        apply argmaxIcc_eq_of_goodPath_max hg₁
          (le_trans hp_valid.1 (le_of_lt (lt_trans hp_valid.2.1 hp_valid.2.2.1))) hp_valid.2.2.2
        · constructor
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp3_r]; exact le_of_lt hp3_hi
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp4_r]; exact le_of_lt hp4_lo
        · intro s hs
          refine hmax2 s ⟨le_trans ?_ hs.1, le_trans hs.2 ?_⟩
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp3_r]; exact le_of_lt hp3_lo
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp4_r]; exact le_of_lt hp4_hi
      have hfs1_eq : argmaxIcc (fun t => Wflip fl t ω₂) (Real.toNNReal q₁) (Real.toNNReal q₂) = f s₁ := by
        apply argmaxIcc_eq_of_goodPath_max hg₂' hq_valid.1 hq_valid.2.1
        · constructor
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r]; exact le_of_lt hq1_hi
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq2_r]; exact le_of_lt hq2_lo
        · intro s hs
          have hs_mem_fv : s ∈ Icc (f u₁) (f v₁) := ⟨le_trans (by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq1_r]; exact le_of_lt hq1_lo) hs.1,
            le_trans hs.2 (by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq2_r]; exact le_of_lt hq2_hi)⟩
          obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (le_of_lt (lt_trans hu1_s1 hs1_v1))
            hf_cont.continuousOn hs_mem_fv
          rw [hconj' t, hconj' s₁]; exact hφ_mono.monotone (hmax1 t ht)
      have hfs2_eq : argmaxIcc (fun t => Wflip fl t ω₂) (Real.toNNReal q₃) (Real.toNNReal q₄) = f s₂ := by
        apply argmaxIcc_eq_of_goodPath_max hg₂'
          (le_trans hq_valid.1 (le_of_lt (lt_trans hq_valid.2.1 hq_valid.2.2.1))) hq_valid.2.2.2
        · constructor
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq3_r]; exact le_of_lt hq3_hi
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq4_r]; exact le_of_lt hq4_lo
        · intro s hs
          have hs_mem_fv : s ∈ Icc (f u₂) (f v₂) := ⟨le_trans (by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq3_r]; exact le_of_lt hq3_lo) hs.1,
            le_trans hs.2 (by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq4_r]; exact le_of_lt hq4_hi)⟩
          obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (le_of_lt (lt_trans hu2_s2 hs2_v2))
            hf_cont.continuousOn hs_mem_fv
          rw [hconj' t, hconj' s₂]; exact hφ_mono.monotone (hmax2 t ht)
      have hs12 : s₁ < s₂ := lt_of_lt_of_le hs1_v1 (le_trans hv1_1 (le_trans hu2_1 (le_of_lt hu2_s2)))
      have hfs12 : f s₁ < f s₂ := hf_mono hs12
      refine mem_iUnion.mpr ⟨(fl, pQ, qQ), hG, mem_iInter.mpr fun k => ?_⟩
      change bitOf false pQ k ω₁ = bitOf fl qQ k ω₂
      dsimp [bitOf, pQ, qQ]
      have hfl0 : (fun t => Wflip false t ω₁) = (fun t => W t ω₁) := rfl
      rw [hfl0, hs1_eq, hs2_eq, hfs1_eq, hfs2_eq]
      rw [(recSeqTop_eq_recSeq hg₁ hs12 k).2.2.2.2,
          (recSeqTop_eq_recSeq hg₂' hfs12 k).2.2.2.2,
          (recSeq_conj hg₁ hf_cont hf_mono hf_top hφ_mono hconj' hs12 k).2.2.2.2]
    · exact Or.inl hG
  rw [ae_iff]
  simp only [not_not]
  exact measure_mono_null hcover (measure_union_null hbad_pair_null (measure_iUnion_null hMatch_zero))

end OMA_344653

theorem OMA.solution : type_of% @OMA.S_mo_344653.main := by
  intro Ω _ P _ W hW
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω => W t ω - W 0 ω
  have hW₀ : OMA_344653.IsBM P W₀ := OMA_344653.isBM_sub_zero hW
  have h0 : ∀ ω, W₀ 0 ω = 0 := fun ω => by simp [W₀]
  filter_upwards [OMA_344653.ae_no_continuous_reduction_zero hW₀ h0] with p hp
  rintro ⟨f, hf_cont, hred⟩
  apply hp
  refine ⟨f, hf_cont, fun t s => ?_⟩
  simp only [W₀, sub_left_inj]
  exact hred t s

