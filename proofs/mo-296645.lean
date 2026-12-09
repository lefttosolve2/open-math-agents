import OMAStatements.S_mo_296645

open OMA.S_mo_296645 MeasureTheory Set Metric

namespace OMA.P_mo_296645

/-- Convexity of `t ↦ t^p`: `(a+b)^p ≤ 2^(p-1) (a^p + b^p)`. -/
lemma add_rpow_le_two (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow a b hp
  exact_mod_cast h

lemma far_kernel_le (t r : ℝ) (ht : 1 ≤ t) (hr : 0 ≤ r) :
    t ^ (-r) ≤ 2 ^ r * (1 + t) ^ (-r) := by
  have ht0 : 0 < t := by linarith
  have h1 : t ^ (-r) = (t⁻¹) ^ r := by
    rw [Real.rpow_neg ht0.le, Real.inv_rpow ht0.le]
  have h2 : (2 : ℝ) ^ r * (1 + t) ^ (-r) = (2 / (1 + t)) ^ r := by
    rw [Real.rpow_neg (by linarith), Real.div_rpow (by norm_num) (by linarith), div_eq_mul_inv]
  rw [h1, h2]
  apply Real.rpow_le_rpow (by positivity) _ hr
  rw [inv_eq_one_div, div_le_div_iff₀ ht0 (by linarith)]
  linarith

/-- The near-diagonal kernel `t ↦ 1_{t<1} t^s`. -/
noncomputable def nearK (s : ℝ) : ℝ → ENNReal :=
  (Iio (1 : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ s))

/-- The far kernel `t ↦ 1_{t≥1} t^(-r)`. -/
noncomputable def farK (r : ℝ) : ℝ → ENNReal :=
  (Ici (1 : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ (-r)))

lemma nearK_measurable (s : ℝ) : Measurable (nearK s) :=
  (ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).indicator measurableSet_Iio

lemma farK_measurable (r : ℝ) : Measurable (farK r) :=
  (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-r))).indicator measurableSet_Ici

/-- The pointwise domination of the Gagliardo integrand. -/
lemma pointwise (α β p N fx fy gx gy d : ℝ) (hd : 0 ≤ d) (hα : 0 < α) (hp : 1 ≤ p)
    (hgx : 0 ≤ gx) (hgy : 0 ≤ gy) (H : |fx - fy| ≤ d ^ α * (gx + gy)) :
    ENNReal.ofReal (|fx - fy| ^ p / d ^ (N + β * p)) ≤
      ENNReal.ofReal (2 ^ (p - 1) * gx ^ p) * nearK ((α - β) * p - N) d
      + ENNReal.ofReal (2 ^ (p - 1) * gy ^ p) * nearK ((α - β) * p - N) d
      + ENNReal.ofReal (2 ^ (p - 1) * |fx| ^ p) * farK (N + β * p) d
      + ENNReal.ofReal (2 ^ (p - 1) * |fy| ^ p) * farK (N + β * p) d := by
  have hp0 : 0 < p := by linarith
  rcases hd.lt_or_eq with hdpos | hd0
  · rcases lt_or_ge d 1 with hd1 | hd1
    · have hn : nearK ((α - β) * p - N) d = ENNReal.ofReal (d ^ ((α - β) * p - N)) := by
        unfold nearK
        rw [Set.indicator_of_mem (show d ∈ Iio (1 : ℝ) from hd1)]
      have hf : farK (N + β * p) d = 0 := by
        unfold farK
        rw [Set.indicator_of_notMem (show d ∉ Ici (1 : ℝ) from fun h => (not_le.mpr hd1) h)]
      rw [hn, hf, mul_zero, mul_zero, add_zero, add_zero, ← ENNReal.ofReal_mul,
        ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
      · apply ENNReal.ofReal_le_ofReal
        have h1 : |fx - fy| ^ p ≤ (d ^ α * (gx + gy)) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) H hp0.le
        have h2 : (d ^ α * (gx + gy)) ^ p = d ^ (α * p) * (gx + gy) ^ p := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd]
        have h3 : (gx + gy) ^ p ≤ 2 ^ (p - 1) * (gx ^ p + gy ^ p) :=
          add_rpow_le_two gx gy p hgx hgy hp
        have h4 : d ^ (α * p) = d ^ ((α - β) * p - N) * d ^ (N + β * p) := by
          rw [← Real.rpow_add hdpos]
          congr 1
          ring
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hdpos _)]
        calc |fx - fy| ^ p ≤ d ^ (α * p) * (gx + gy) ^ p := h1.trans h2.le
          _ ≤ d ^ (α * p) * (2 ^ (p - 1) * (gx ^ p + gy ^ p)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (2 ^ (p - 1) * gx ^ p * d ^ ((α - β) * p - N)
                + 2 ^ (p - 1) * gy ^ p * d ^ ((α - β) * p - N)) * d ^ (N + β * p) := by
            rw [h4]; ring
      all_goals positivity
    · have hn : nearK ((α - β) * p - N) d = 0 := by
        unfold nearK
        rw [Set.indicator_of_notMem (show d ∉ Iio (1 : ℝ) from fun h => (not_lt.mpr hd1) h)]
      have hf : farK (N + β * p) d = ENNReal.ofReal (d ^ (-(N + β * p))) := by
        unfold farK
        rw [Set.indicator_of_mem (show d ∈ Ici (1 : ℝ) from hd1)]
      rw [hn, hf, mul_zero, mul_zero, zero_add, zero_add, ← ENNReal.ofReal_mul,
        ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
      · apply ENNReal.ofReal_le_ofReal
        have h1 : |fx - fy| ^ p ≤ (|fx| + |fy|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hp0.le
        have h3 : (|fx| + |fy|) ^ p ≤ 2 ^ (p - 1) * (|fx| ^ p + |fy| ^ p) :=
          add_rpow_le_two _ _ p (abs_nonneg _) (abs_nonneg _) hp
        rw [Real.rpow_neg hd, div_eq_mul_inv]
        have hinv : 0 ≤ (d ^ (N + β * p))⁻¹ := by positivity
        calc |fx - fy| ^ p * (d ^ (N + β * p))⁻¹
            ≤ (2 ^ (p - 1) * (|fx| ^ p + |fy| ^ p)) * (d ^ (N + β * p))⁻¹ :=
              mul_le_mul_of_nonneg_right (h1.trans h3) hinv
          _ = 2 ^ (p - 1) * |fx| ^ p * (d ^ (N + β * p))⁻¹
                + 2 ^ (p - 1) * |fy| ^ p * (d ^ (N + β * p))⁻¹ := by ring
      all_goals positivity
  · subst hd0
    have h0 : |fx - fy| = 0 := by
      have : |fx - fy| ≤ 0 := by
        simpa [Real.zero_rpow hα.ne'] using H
      exact le_antisymm this (abs_nonneg _)
    rw [h0, Real.zero_rpow hp0.ne', zero_div, ENNReal.ofReal_zero]
    exact zero_le

variable {n : ℕ}

lemma near_finite (hn : 0 < n) (s : ℝ) (hs : -(n : ℝ) < s) :
    ∫⁻ h : EuclideanSpace ℝ (Fin n), nearK s ‖h‖ < ⊤ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    rw [finrank_euclideanSpace_fin]
    exact hn
  have hint : IntegrableOn (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ s) (ball 0 1) volume := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun t : ℝ => t ^ s)]
    rw [finrank_euclideanSpace_fin]
    have h1 : IntegrableOn (fun y : ℝ => y ^ ((n : ℝ) - 1 + s)) (Ioo 0 1) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add hy.1]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  have heq : (fun h : EuclideanSpace ℝ (Fin n) => nearK s ‖h‖) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun h => ENNReal.ofReal (‖h‖ ^ s)) := by
    ext h
    by_cases hh : ‖h‖ < 1
    · rw [Set.indicator_of_mem (by simpa using hh)]
      unfold nearK
      rw [Set.indicator_of_mem (show ‖h‖ ∈ Iio (1 : ℝ) from hh)]
    · rw [Set.indicator_of_notMem (by simpa using hh)]
      unfold nearK
      rw [Set.indicator_of_notMem (show ‖h‖ ∉ Iio (1 : ℝ) from hh)]
  rw [heq, lintegral_indicator measurableSet_ball]
  exact hint.lintegral_lt_top

lemma far_finite (r : ℝ) (hr : (n : ℝ) < r) :
    ∫⁻ h : EuclideanSpace ℝ (Fin n), farK r ‖h‖ < ⊤ := by
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg n) hr.le
  have hle : ∀ h : EuclideanSpace ℝ (Fin n),
      farK r ‖h‖ ≤ ENNReal.ofReal (2 ^ r) * ENNReal.ofReal ((1 + ‖h‖) ^ (-r)) := by
    intro h
    by_cases hh : 1 ≤ ‖h‖
    · unfold farK
      rw [Set.indicator_of_mem (show ‖h‖ ∈ Ici (1 : ℝ) from hh), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (far_kernel_le _ _ hh hr0)
    · unfold farK
      rw [Set.indicator_of_notMem (show ‖h‖ ∉ Ici (1 : ℝ) from hh)]
      exact zero_le
  calc ∫⁻ h : EuclideanSpace ℝ (Fin n), farK r ‖h‖
      ≤ ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (2 ^ r) * ENNReal.ofReal ((1 + ‖h‖) ^ (-r)) :=
        lintegral_mono hle
    _ = ENNReal.ofReal (2 ^ r) *
          ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) ^ (-r)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (finite_integral_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hr))

lemma lp_finite (p : ℝ) (hp : 0 < p) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : MemLp u (ENNReal.ofReal p)) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (c * |u x| ^ p) < ⊤ := by
  have hne : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]
    linarith
  have h := hu.integrable_norm_rpow hne ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  have h2 := (h.const_mul c).lintegral_lt_top
  simpa [Real.norm_eq_abs] using h2

/-- Convolution-type double integrals of a product `U(x) K(|x-y|)` are finite. -/
lemma conv_finite (K : ℝ → ENNReal) (hK : Measurable K)
    (hKfin : ∫⁻ h : EuclideanSpace ℝ (Fin n), K ‖h‖ < ⊤)
    (U : EuclideanSpace ℝ (Fin n) → ENNReal) (hU : AEMeasurable U volume)
    (hUfin : ∫⁻ x, U x < ⊤) :
    ∫⁻ z, U z.1 * K ‖z.1 - z.2‖ ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) < ⊤ ∧
    ∫⁻ z, U z.2 * K ‖z.1 - z.2‖ ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) < ⊤ := by
  have hKm : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      K ‖z.1 - z.2‖) := hK.comp (measurable_fst.sub measurable_snd).norm
  constructor
  · have hprod : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        U z.1 * K ‖z.1 - z.2‖) ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) :=
      hU.comp_fst.mul hKm.aemeasurable
    rw [lintegral_prod _ hprod]
    have hx : ∀ x : EuclideanSpace ℝ (Fin n),
        ∫⁻ y, U x * K ‖x - y‖ = U x * ∫⁻ h : EuclideanSpace ℝ (Fin n), K ‖h‖ := by
      intro x
      have hm : Measurable (fun y : EuclideanSpace ℝ (Fin n) => K ‖x - y‖) :=
        hK.comp (measurable_const.sub measurable_id).norm
      rw [lintegral_const_mul _ hm]
      congr 1
      have hsym : (fun y : EuclideanSpace ℝ (Fin n) => K ‖x - y‖) =
          (fun y => (fun h : EuclideanSpace ℝ (Fin n) => K ‖h‖) (y - x)) := by
        ext y
        rw [norm_sub_rev]
      rw [hsym]
      exact lintegral_sub_right_eq_self (fun h : EuclideanSpace ℝ (Fin n) => K ‖h‖) x
    simp only [hx]
    rw [lintegral_mul_const' _ _ hKfin.ne]
    exact ENNReal.mul_lt_top hUfin hKfin
  · have hprod : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        U z.2 * K ‖z.1 - z.2‖) ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) :=
      hU.comp_snd.mul hKm.aemeasurable
    rw [lintegral_prod_symm _ hprod]
    have hy : ∀ y : EuclideanSpace ℝ (Fin n),
        ∫⁻ x, U y * K ‖x - y‖ = U y * ∫⁻ h : EuclideanSpace ℝ (Fin n), K ‖h‖ := by
      intro y
      have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => K ‖x - y‖) :=
        hK.comp (measurable_id.sub measurable_const).norm
      rw [lintegral_const_mul _ hm]
      congr 1
      exact lintegral_sub_right_eq_self (fun h : EuclideanSpace ℝ (Fin n) => K ‖h‖) y
    simp only [hy]
    rw [lintegral_mul_const' _ _ hKfin.ne]
    exact ENNReal.mul_lt_top hUfin hKfin

/-- Finiteness of the integral of a sum of four finite integrals. -/
lemma four_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) (T1 T2 T3 T4 : X → ENNReal)
    (h1 : AEMeasurable T1 μ) (h2 : AEMeasurable T2 μ) (h3 : AEMeasurable T3 μ)
    (f1 : ∫⁻ x, T1 x ∂μ < ⊤) (f2 : ∫⁻ x, T2 x ∂μ < ⊤) (f3 : ∫⁻ x, T3 x ∂μ < ⊤)
    (f4 : ∫⁻ x, T4 x ∂μ < ⊤) :
    ∫⁻ x, (T1 x + T2 x + T3 x + T4 x) ∂μ < ⊤ := by
  have h12 : AEMeasurable (fun x => T1 x + T2 x) μ := h1.add h2
  have h123 : AEMeasurable (fun x => T1 x + T2 x + T3 x) μ := h12.add h3
  rw [lintegral_add_left' h123, lintegral_add_left' h12, lintegral_add_left' h1]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨f1, f2⟩, f3⟩, f4⟩

end OMA.P_mo_296645

open OMA.P_mo_296645 in
theorem OMA.solution : type_of% @OMA.S_mo_296645.main := by
  intro n α β p hn hβ hβα hα1 hp f hf
  obtain ⟨hfL, g, hgL, hg0, hH⟩ := hf
  refine ⟨hfL, ?_⟩
  have hp0 : 0 < p := by linarith
  have hα : 0 < α := by linarith
  have hfm : AEMeasurable f volume := hfL.1.aemeasurable
  have hgm : AEMeasurable g volume := hgL.1.aemeasurable
  have hs : -(n : ℝ) < (α - β) * p - n := by nlinarith
  have hr : (n : ℝ) < n + β * p := by nlinarith
  have hNf := near_finite hn ((α - β) * p - n) hs
  have hFf := far_finite (n := n) (n + β * p) hr
  -- the four L^1 densities
  have hG : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (2 ^ (p - 1) * g x ^ p)) volume :=
    ((hgm.pow_const p).const_mul _).ennreal_ofReal
  have hF : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (2 ^ (p - 1) * |f x| ^ p)) volume :=
    ((hfm.abs.pow_const p).const_mul _).ennreal_ofReal
  have hGfin : ∫⁻ x, ENNReal.ofReal (2 ^ (p - 1) * g x ^ p) < ⊤ := by
    have h := lp_finite p hp0 g hgL (2 ^ (p - 1))
    have he : ∀ x, |g x| = g x := fun x => abs_of_nonneg (hg0 x)
    simpa [he] using h
  have hFfin : ∫⁻ x, ENNReal.ofReal (2 ^ (p - 1) * |f x| ^ p) < ⊤ := lp_finite p hp0 f hfL _
  obtain ⟨hT1, hT2⟩ := conv_finite _ (nearK_measurable ((α - β) * p - n)) hNf _ hG hGfin
  obtain ⟨hT3, hT4⟩ := conv_finite _ (farK_measurable (n + β * p)) hFf _ hF hFfin
  -- measurability on the product
  have hKn : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      nearK ((α - β) * p - n) ‖z.1 - z.2‖) :=
    (nearK_measurable _).comp (measurable_fst.sub measurable_snd).norm
  have hKf : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      farK (n + β * p) ‖z.1 - z.2‖) :=
    (farK_measurable _).comp (measurable_fst.sub measurable_snd).norm
  have hm1 := hG.comp_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) |>.mul hKn.aemeasurable
  have hm2 := hG.comp_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) |>.mul hKn.aemeasurable
  have hm3 := hF.comp_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) |>.mul hKf.aemeasurable
  have hΦ : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (|f z.1 - f z.2| ^ p / ‖z.1 - z.2‖ ^ ((n : ℝ) + β * p)))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) := by
    have h1 := hfm.comp_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    have h2 := hfm.comp_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    have h3 : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ‖z.1 - z.2‖ ^ ((n : ℝ) + β * p)) :=
      ((measurable_fst.sub measurable_snd).norm).pow_const _
    exact (((h1.sub h2).abs.pow_const p).div h3.aemeasurable).ennreal_ofReal
  have hpt : ∀ᵐ z ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume),
      ENNReal.ofReal (|f z.1 - f z.2| ^ p / ‖z.1 - z.2‖ ^ ((n : ℝ) + β * p)) ≤
        ENNReal.ofReal (2 ^ (p - 1) * g z.1 ^ p) * nearK ((α - β) * p - n) ‖z.1 - z.2‖
        + ENNReal.ofReal (2 ^ (p - 1) * g z.2 ^ p) * nearK ((α - β) * p - n) ‖z.1 - z.2‖
        + ENNReal.ofReal (2 ^ (p - 1) * |f z.1| ^ p) * farK (n + β * p) ‖z.1 - z.2‖
        + ENNReal.ofReal (2 ^ (p - 1) * |f z.2| ^ p) * farK (n + β * p) ‖z.1 - z.2‖ := by
    filter_upwards [hH] with z hz
    exact pointwise α β p n (f z.1) (f z.2) (g z.1) (g z.2) ‖z.1 - z.2‖ (norm_nonneg _) hα
      hp.le (hg0 _) (hg0 _) hz
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|f x - f y| ^ p / ‖x - y‖ ^ ((n : ℝ) + β * p))
      = ∫⁻ z, ENNReal.ofReal (|f z.1 - f z.2| ^ p / ‖z.1 - z.2‖ ^ ((n : ℝ) + β * p))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) :=
        (lintegral_prod _ hΦ).symm
    _ ≤ ∫⁻ z, (ENNReal.ofReal (2 ^ (p - 1) * g z.1 ^ p) * nearK ((α - β) * p - n) ‖z.1 - z.2‖
        + ENNReal.ofReal (2 ^ (p - 1) * g z.2 ^ p) * nearK ((α - β) * p - n) ‖z.1 - z.2‖
        + ENNReal.ofReal (2 ^ (p - 1) * |f z.1| ^ p) * farK (n + β * p) ‖z.1 - z.2‖
        + ENNReal.ofReal (2 ^ (p - 1) * |f z.2| ^ p) * farK (n + β * p) ‖z.1 - z.2‖)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) := lintegral_mono_ae hpt
    _ < ⊤ := four_sum _ _ _ _ _ hm1 hm2 hm3 hT1 hT2 hT3 hT4
