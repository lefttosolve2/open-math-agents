import OMAStatements.S_mo_486333
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

namespace OMA.Mo486333

open OMA.S_mo_486333

theorem measurable_simplex : MeasurableSet simplex := by
  unfold simplex
  change MeasurableSet ({p : Point | 0 ≤ p.1} ∩ ({p : Point | 0 ≤ p.2.1} ∩
    ({p : Point | 0 ≤ p.2.2} ∩ {p : Point | p.1 + p.2.1 + p.2.2 ≤ 1})))
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const (by fun_prop : Measurable fun p : Point => p.2.1)).inter
    ((measurableSet_le measurable_const (by fun_prop : Measurable fun p : Point => p.2.2)).inter
    (measurableSet_le (by fun_prop) measurable_const)))

theorem measurable_pullback : Measurable (fun v : Point × ℝ => pullback v.2 v.1) := by
  unfold pullback
  fun_prop

theorem measurable_weight (a : ℝ) :
    Measurable (fun t : ℝ => ENNReal.ofReal ((1-t)^(-a))) := by
  fun_prop

theorem affine_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (v : Measure E) [v.IsAddHaarMeasure]
    (b : E) {r : ℝ} (hr : r ≠ 0) :
    Measure.map (fun x => b + r • x) v =
      ENNReal.ofReal (abs (r ^ Module.finrank ℝ E)⁻¹) • v := by
  change Measure.map ((b + ·) ∘ (r • ·)) v = _
  have hb : Measurable (fun x : E => b + x) := by fun_prop
  rw [← Measure.map_map hb (measurable_const_smul r),
    Measure.map_addHaar_smul v hr, Measure.map_smul,
    (measurePreserving_add_left v b).map_eq]

theorem pullback_preimage {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pullback t ⁻¹' simplex = {p : Point | t ≤ p.1} ∩ simplex := by
  have h : 0 < 1 - t := sub_pos.mpr ht.2
  ext p
  simp only [mem_preimage, mem_inter_iff, simplex, mem_ofPred_eq, pullback]
  simp only [le_div_iff₀ h, zero_mul, sub_nonneg, ← add_div, div_le_iff₀ h, one_mul]
  constructor
  · rintro ⟨hx, hy, hz, hs⟩
    exact ⟨hx, ht.1.le.trans hx, hy, hz, by linarith⟩
  · rintro ⟨hx, _, hy, hz, hs⟩
    exact ⟨hx, hy, hz, by linarith⟩

-- The time-t pullback takes the simplex slice back to the whole simplex.
theorem map_pullback {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Measure.map (pullback t) (μ.restrict {p : Point | t ≤ p.1}) =
      ENNReal.ofReal ((1-t)^3) • μ := by
  have h : 0 < 1 - t := sub_pos.mpr ht.2
  rw [μ, Measure.restrict_restrict (measurableSet_le measurable_const measurable_fst),
    ← pullback_preimage ht,
    ← Measure.restrict_map (by unfold pullback; fun_prop) measurable_simplex]
  have he : pullback t = fun p : Point => (-(t / (1-t)), 0, 0) + (1-t)⁻¹ • p := by
    funext p
    change ((p.1-t)/(1-t), p.2.1/(1-t), p.2.2/(1-t)) =
      (-(t/(1-t))+(1-t)⁻¹*p.1, 0+(1-t)⁻¹*p.2.1, 0+(1-t)⁻¹*p.2.2)
    simp only [Prod.mk.injEq, zero_add, div_eq_mul_inv]
    constructor
    · ring
    · exact ⟨mul_comm _ _, mul_comm _ _⟩
  have hv : (volume : Measure Point).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
    have : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ)
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
  rw [he, affine_map volume _ (inv_ne_zero h.ne'), Measure.restrict_smul,
    Module.finrank_prod, Module.finrank_prod, Module.finrank_self, inv_pow, inv_inv,
    abs_of_nonneg (pow_nonneg h.le _)]

noncomputable def truncVolume : Measure ℝ := volume.restrict (Ioo 0 1)

instance : SigmaFinite μ := by
  unfold μ
  infer_instance

instance : SigmaFinite truncVolume := by
  unfold truncVolume
  infer_instance

noncomputable def weight (a t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1-t)^(-a))

noncomputable def kernel (a : ℝ) (f : Point → ℝ≥0∞) (p : Point) (t : ℝ) : ℝ≥0∞ :=
  ({q : Point | t ≤ q.1} : Set Point).indicator
    (fun q => weight a t * f (pullback t q)) p

theorem measurable_kernel (a : ℝ) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (kernel a f)) := by
  classical
  change Measurable (fun v : Point × ℝ => if v.2 ≤ v.1.1 then
    weight a v.2 * f (pullback v.2 v.1) else 0)
  exact Measurable.ite (measurableSet_le measurable_snd (measurable_fst.fst))
    (((measurable_weight a).comp measurable_snd).mul (hf.comp measurable_pullback))
    measurable_const

theorem J_kernel {a : ℝ} {f : Point → ℝ≥0∞} {p : Point} (hp : p ∈ simplex) :
    J a f p = ∫⁻ t, kernel a f p t ∂truncVolume := by
  classical
  have hp' : p.1 ≤ 1 := by
    rcases hp with ⟨_, hy, hz, hs⟩
    linarith
  change (∫⁻ t in Ioo 0 p.1, weight a t * f (pullback t p)) = _
  have hK : (fun t => kernel a f p t) =
      (Iic p.1).indicator (fun t => weight a t * f (pullback t p)) := by
    ext t
    simp only [kernel, indicator, mem_ofPred_eq, mem_Iic]
  rw [hK, lintegral_indicator measurableSet_Iic, truncVolume,
    Measure.restrict_restrict measurableSet_Iic]
  congr 1
  apply Measure.restrict_congr_set
  apply eventuallyEq_set.2
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ p.1 := by
    rw [ae_iff]
    convert measure_singleton (μ := (volume : Measure ℝ)) p.1 using 1
    congr 1
    ext t
    simp
  filter_upwards [hne] with t ht
  change (0 < t ∧ t < p.1) ↔ (t ≤ p.1 ∧ 0 < t ∧ t < 1)
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨hx.le, h₀, hx.trans_le hp'⟩
  · rintro ⟨hx, h₀, _⟩
    exact ⟨h₀, lt_of_le_of_ne hx ht⟩

theorem pullback_qmp {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    QuasiMeasurePreserving (pullback t) (μ.restrict {p : Point | t ≤ p.1}) μ := by
  refine ⟨by unfold pullback; fun_prop, ?_⟩
  rw [map_pullback ht]
  exact Measure.smul_absolutelyContinuous

-- A simplex null set has null pullback on almost every time section.
theorem J_congr (a : ℝ) {f g : Point → ℝ≥0∞} (hfg : f =ᵐ[μ] g) :
    J a f =ᵐ[μ] J a g := by
  obtain ⟨s, hs, hsm, hs0⟩ := exists_measurable_superset_of_null (show μ {x | f x ≠ g x} = 0 from hfg)
  have hgood : ∀ᵐ q ∂μ, q ∉ s := by
    rw [ae_iff]
    convert hs0 using 1
    congr 1
    ext
    simp
  have hswap : ∀ᵐ v ∂truncVolume.prod μ, v.1 ≤ v.2.1 → pullback v.1 v.2 ∉ s := by
    have hm : MeasurableSet {v : ℝ × Point | v.1 ≤ v.2.1 → pullback v.1 v.2 ∉ s} := by
      have he : {v : ℝ × Point | v.1 ≤ v.2.1 → pullback v.1 v.2 ∉ s} =
          ({v : ℝ × Point | v.1 ≤ v.2.1} ∩ (fun v : ℝ × Point => pullback v.1 v.2) ⁻¹' s)ᶜ := by
        ext v
        simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq]
        tauto
      rw [he]
      exact ((measurableSet_le measurable_fst measurable_snd.fst).inter
        (hsm.preimage (measurable_pullback.comp measurable_swap))).compl
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    exact (ae_restrict_iff' (measurableSet_le measurable_const measurable_fst)).1
      ((pullback_qmp ht).ae hgood)
  have hh : ∀ᵐ v ∂μ.prod truncVolume, v.2 ≤ v.1.1 → pullback v.2 v.1 ∉ s :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Point)) measurable_simplex,
    Measure.ae_ae_of_ae_prod hh] with p hp hp'
  rw [J_kernel hp, J_kernel hp]
  apply lintegral_congr_ae
  filter_upwards [hp'] with t ht
  by_cases h : t ≤ p.1
  · have he : f (pullback t p) = g (pullback t p) := not_ne_iff.mp (fun hh => ht h (hs hh))
    simp [kernel, h, he]
  · simp [kernel, h]

theorem J_aemeasurable (a : ℝ) {f : Point → ℝ≥0∞} (hf : AEMeasurable f μ) :
    AEMeasurable (J a f) μ := by
  have h := (measurable_kernel a hf.measurable_mk).lintegral_prod_right (ν := truncVolume)
  apply h.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Point)) measurable_simplex,
    J_congr a hf.ae_eq_mk] with p hp he
  exact (J_kernel hp).symm.trans he.symm

theorem weight_mul_jacobian (a t : ℝ) (ht : t < 1) :
    weight a t * ENNReal.ofReal ((1-t)^3) = ENNReal.ofReal ((1-t)^(3-a)) := by
  have h : 0 < 1 - t := sub_pos.mpr ht
  rw [weight, ← ENNReal.ofReal_mul (Real.rpow_nonneg h.le _), ← Real.rpow_natCast,
    ← Real.rpow_add h]
  congr 1
  ring_nf

-- Tonelli and the affine Jacobian give the total mass of the operator.
theorem J_mass_measurable (a : ℝ) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, J a f p ∂μ) =
      (∫⁻ t, ENNReal.ofReal ((1-t)^(3-a)) ∂truncVolume) * (∫⁻ p, f p ∂μ) := by
  calc
    (∫⁻ p, J a f p ∂μ) = ∫⁻ p, ∫⁻ t, kernel a f p t ∂truncVolume ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Point)) measurable_simplex] with p hp
      exact J_kernel hp
    _ = ∫⁻ t, ∫⁻ p, kernel a f p t ∂μ ∂truncVolume :=
      lintegral_lintegral_swap (measurable_kernel a hf).aemeasurable
    _ = ∫⁻ t, ENNReal.ofReal ((1-t)^(3-a)) * (∫⁻ p, f p ∂μ) ∂truncVolume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
      have hpb : Measurable (pullback t) := by unfold pullback; fun_prop
      unfold kernel
      rw [lintegral_indicator (measurableSet_le measurable_const measurable_fst),
        lintegral_const_mul' (weight a t) (fun p => f (pullback t p)) (by exact ENNReal.ofReal_ne_top),
        ← lintegral_map hf hpb,
        map_pullback ht, lintegral_smul_measure]
      change weight a t * (ENNReal.ofReal ((1-t)^3) * _) = _
      rw [← mul_assoc, weight_mul_jacobian a t ht.2]
    _ = _ := lintegral_mul_const _ (by fun_prop)

theorem J_mass (a : ℝ) {f : Point → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ p, J a f p ∂μ) =
      (∫⁻ t, ENNReal.ofReal ((1-t)^(3-a)) ∂truncVolume) * (∫⁻ p, f p ∂μ) := by
  rw [lintegral_congr_ae (J_congr a hf.ae_eq_mk), J_mass_measurable a hf.measurable_mk,
    ← lintegral_congr_ae hf.ae_eq_mk]

theorem powerIntegral {u r : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : -1 < r) :
    (∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1-t)^r)) =
      ENNReal.ofReal ((1-(1-u)^(r+1))/(r+1)) := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 1-u) (b := 1) hr).comp_sub_left 1
  have hi' : IntervalIntegrable (fun t : ℝ => (1-t)^r) volume 0 u := by
    simpa using hi.symm
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hi'.1]
  · rw [← intervalIntegral.integral_of_le hu.1,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^r) 1, sub_zero,
      integral_rpow (Or.inl hr), Real.one_rpow]
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans hu.2)) _

theorem powerIntegral_two_thirds :
    (∫⁻ t, ENNReal.ofReal ((1-t)^(3-(7/3 : ℝ))) ∂truncVolume) = (3/5 : ℝ≥0∞) := by
  rw [truncVolume, powerIntegral (u := 1) (by simp) (by norm_num)]
  norm_num [Real.zero_rpow (show 3 - (7/3 : ℝ) + 1 ≠ 0 by norm_num),
    ENNReal.ofReal_div_of_pos]

theorem powerIntegral_zero :
    (∫⁻ t, ENNReal.ofReal ((1-t)^(3-(3 : ℝ))) ∂truncVolume) = 1 := by
  simp [truncVolume, Real.volume_Ioo]

-- Two successive pullbacks combine at time t + (1 - t) * s.
theorem pullback_comp (p : Point) {t s : ℝ} (ht : t < 1) (hs : s < 1) :
    pullback s (pullback t p) = pullback (t+(1-t)*s) p := by
  have ht' : 1-t ≠ 0 := (sub_pos.mpr ht).ne'
  have hs' : 1-s ≠ 0 := (sub_pos.mpr hs).ne'
  have he : 1-(t+(1-t)*s) = (1-t)*(1-s) := by ring
  simp only [pullback, Prod.mk.injEq, he]
  constructor
  · field_simp
    ring
  · constructor <;> field_simp

theorem interval_affine {t x : ℝ} (ht : t < 1) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s in Ioo 0 ((x-t)/(1-t)), f (t+(1-t)*s)) =
      ENNReal.ofReal ((1-t)⁻¹) * ∫⁻ u in Ioo t x, f u := by
  have h : 0 < 1-t := sub_pos.mpr ht
  let A : ℝ → ℝ := fun s => t+(1-t)*s
  have hA : Measurable A := by dsimp [A]; fun_prop
  have hpre : A ⁻¹' Ioo t x = Ioo 0 ((x-t)/(1-t)) := by
    ext s
    change (t < t+(1-t)*s ∧ t+(1-t)*s < x) ↔ (0 < s ∧ s < (x-t)/(1-t))
    rw [lt_div_iff₀ h, mul_comm s (1-t)]
    constructor
    · intro ⟨h₁, h₂⟩
      exact ⟨(mul_pos_iff_of_pos_left h).1 (by linarith), by linarith⟩
    · intro ⟨h₁, h₂⟩
      have hh := mul_pos h h₁
      exact ⟨by linarith, by linarith⟩
  change (∫⁻ s in _, f (A s)) = _
  rw [← lintegral_map hf hA, ← hpre, ← Measure.restrict_map hA measurableSet_Ioo]
  change (∫⁻ u, f u ∂(Measure.map (fun s : ℝ => t+(1-t) • s) volume).restrict (Ioo t x)) = _
  rw [affine_map volume t h.ne', Module.finrank_self, pow_one,
    abs_of_nonneg (inv_nonneg.mpr h.le), Measure.restrict_smul, lintegral_smul_measure]
  rfl

theorem J3_section {f : Point → ℝ≥0∞} (hf : Measurable f) (p : Point)
    (hp : p.1 ≤ 1) {t : ℝ} (ht : t < 1) :
    J 3 f (pullback t p) =
      ENNReal.ofReal ((1-t)^2) * ∫⁻ u in Ioo t p.1, weight 3 u * f (pullback u p) := by
  have h : 0 < 1-t := sub_pos.mpr ht
  have hF : Measurable (fun u => weight 3 u * f (pullback u p)) :=
    (measurable_weight 3).mul (hf.comp (measurable_pullback.comp (measurable_const.prodMk measurable_id)))
  calc
    J 3 f (pullback t p) =
        ∫⁻ s in Ioo 0 ((p.1-t)/(1-t)),
          ENNReal.ofReal ((1-t)^3) *
            (weight 3 (t+(1-t)*s) * f (pullback (t+(1-t)*s) p)) := by
      unfold J
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
      have hs' : s < 1 := hs.2.trans_le ((div_le_iff₀ h).2 (by linarith))
      change weight 3 s * f (pullback s (pullback t p)) = _
      rw [pullback_comp p ht hs', ← mul_assoc]
      congr 1
      have he : 1-(t+(1-t)*s) = (1-t)*(1-s) := by ring
      unfold weight
      rw [he, Real.mul_rpow h.le (sub_nonneg.mpr hs'.le), ← ENNReal.ofReal_mul (pow_nonneg h.le _)]
      congr 1
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add h]
      norm_num
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, interval_affine ht hF, ← mul_assoc]
      rw [← ENNReal.ofReal_mul (pow_nonneg h.le _)]
      congr 2
      field_simp

theorem convolve_section {f : Point → ℝ≥0∞} (hf : Measurable f) (p : Point) (hp : p.1 ≤ 1)
    {t : ℝ} (ht : t < 1) :
    weight (7/3) t * J 3 f (pullback t p) =
      ENNReal.ofReal ((1-t)^(-1/3 : ℝ)) * ∫⁻ u in Ioo t p.1, weight 3 u * f (pullback u p) := by
  have h : 0 < 1-t := sub_pos.mpr ht
  rw [J3_section hf p hp ht, ← mul_assoc, weight,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h.le _), ← Real.rpow_natCast,
    ← Real.rpow_add h]
  congr 2
  norm_num

theorem triangle_swap {A B : ℝ → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) (x : ℝ) :
    (∫⁻ t in Ioo 0 x, A t * ∫⁻ u in Ioo t x, B u) =
      ∫⁻ u in Ioo 0 x, (∫⁻ t in Ioo 0 u, A t) * B u := by
  classical
  let K (t u : ℝ) := if t < u then A t * B u else 0
  have hm : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hA.comp measurable_fst).mul (hB.comp measurable_snd)) measurable_const
  calc
    (∫⁻ t in Ioo 0 x, A t * ∫⁻ u in Ioo t x, B u) =
        ∫⁻ t in Ioo 0 x, ∫⁻ u in Ioo 0 x, K t u := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
      have h : Ioi t ∩ Ioo 0 x = Ioo t x := by
        ext u
        simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h₁, _, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, ht.1.trans h₁, h₂⟩⟩
      have he : K t = (Ioi t).indicator (fun u => A t * B u) := by
        funext u
        simp only [K, indicator, mem_Ioi]
      rw [he, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        h, lintegral_const_mul _ hB]
    _ = ∫⁻ u in Ioo 0 x, ∫⁻ t in Ioo 0 x, K t u :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with u hu
      have h : Iio u ∩ Ioo 0 x = Ioo 0 u := by
        ext t
        simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨h₁, h₂, _⟩ => ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ => ⟨h₂, h₁, h₂.trans hu.2⟩⟩
      have he : (fun t => K t u) = (Iio u).indicator (fun t => A t * B u) := by
        funext t
        simp only [K, indicator, mem_Iio]
      rw [he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        h, lintegral_mul_const _ hA]

theorem convolution {f : Point → ℝ≥0∞} (hf : Measurable f) (p : Point) (hp : p.1 ≤ 1) :
    J (7/3) (J 3 f) p =
      ∫⁻ u in Ioo 0 p.1,
        (∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1-t)^(-1/3 : ℝ))) *
          (weight 3 u * f (pullback u p)) := by
  calc
    J (7/3) (J 3 f) p =
        ∫⁻ t in Ioo 0 p.1, ENNReal.ofReal ((1-t)^(-1/3 : ℝ)) *
          ∫⁻ u in Ioo t p.1, weight 3 u * f (pullback u p) := by
      unfold J at *
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
      exact convolve_section hf p hp (ht.2.trans_le hp)
    _ = _ := triangle_swap (by fun_prop)
      ((measurable_weight 3).mul (hf.comp (measurable_pullback.comp (measurable_const.prodMk measurable_id)))) _

theorem balance_weight {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    weight 3 u =
      weight (7/3) u + (2/3 : ℝ≥0∞) *
        ((∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1-t)^(-1/3 : ℝ))) * weight 3 u) := by
  have h : 0 < 1-u := sub_pos.mpr hu.2
  have hr : (1-u)^(2/3 : ℝ) ≤ 1 := Real.rpow_le_one h.le (by linarith [hu.1]) (by norm_num)
  have hpow : (1-u)^(-(7/3 : ℝ)) = (1-u)^(-3 : ℝ) * (1-u)^(2/3 : ℝ) := by
    rw [← Real.rpow_add h]
    norm_num
  have hc : (2/3 : ℝ≥0∞) = ENNReal.ofReal (2/3 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [hc, powerIntegral ⟨hu.1.le, hu.2.le⟩ (by norm_num)]
  unfold weight
  rw [show (-1/3 : ℝ)+1 = 2/3 by norm_num, hpow]
  rw [← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hr) (by norm_num)),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2/3),
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg h.le _) (Real.rpow_nonneg h.le _))
      (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (sub_nonneg.mpr hr) (by norm_num))
        (Real.rpow_nonneg h.le _)))]
  congr 1
  ring

-- The triangular integral identity gives the resolvent for measurable inputs.
theorem J_resolvent {f : Point → ℝ≥0∞} (hf : Measurable f) (p : Point) (hp : p.1 ≤ 1) :
    J 3 f p = J (7/3) f p + (2/3 : ℝ≥0∞) * J (7/3) (J 3 f) p := by
  rw [convolution hf p hp]
  have hpb : Measurable (fun u => f (pullback u p)) :=
    hf.comp (measurable_pullback.comp (measurable_const.prodMk measurable_id))
  have hc : (2/3 : ℝ≥0∞) ≠ ∞ := by finiteness
  rw [← lintegral_const_mul' (2/3) (fun u =>
    (∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1-t)^(-1/3 : ℝ))) * (weight 3 u * f (pullback u p))) hc]
  change (∫⁻ u in Ioo 0 p.1, weight 3 u * f (pullback u p)) =
    (∫⁻ u in Ioo 0 p.1, weight (7/3) u * f (pullback u p)) + _
  have hA : Measurable (fun u => weight (7/3) u * f (pullback u p)) :=
    (measurable_weight (7/3)).mul hpb
  rw [← lintegral_add_left hA]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with u hu
  conv_lhs => rw [balance_weight ⟨hu.1, hu.2.trans_le hp⟩]
  ring

theorem J_mono {f g : Point → ℝ≥0∞} (h : ∀ p, f p ≤ g p) (a : ℝ) (p : Point) :
    J a f p ≤ J a g p := by
  unfold J
  exact lintegral_mono (fun t => mul_le_mul_of_nonneg_left (h (pullback t p)) zero_le)

theorem explicit_congr {f g : Point → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    explicitSolution f =ᵐ[μ] explicitSolution g := by
  filter_upwards [h, J_congr 3 h] with p h₁ h₂
  simp only [explicitSolution, h₁, h₂]

theorem J_explicit {g : Point → ℝ≥0∞} (hg : Measurable g) (p : Point) :
    J (7/3) (explicitSolution g) p =
      (3/5 : ℝ≥0∞) * J (7/3) g p + (2/5 : ℝ≥0∞) * J (7/3) (J 3 g) p := by
  have hw : Measurable (fun t : ℝ => weight (7/3) t * g (pullback t p)) :=
    (measurable_weight (7/3)).mul
      (hg.comp (measurable_pullback.comp (measurable_const.prodMk measurable_id)))
  have h₁ : (3/5 : ℝ≥0∞) ≠ ∞ := by finiteness
  have h₂ : (2/5 : ℝ≥0∞) ≠ ∞ := by finiteness
  change (∫⁻ t in Ioo 0 p.1, weight (7/3) t *
      ((3/5 : ℝ≥0∞) * g (pullback t p) + (2/5 : ℝ≥0∞) * J 3 g (pullback t p))) = _
  simp_rw [mul_add, mul_left_comm (weight (7/3) _) (3/5),
    mul_left_comm (weight (7/3) _) (2/5)]
  have hm : Measurable (fun t : ℝ => (3/5 : ℝ≥0∞) * (weight (7/3) t * g (pullback t p))) :=
    measurable_const.mul hw
  rw [lintegral_add_left hm,
    lintegral_const_mul' _ _ h₁, lintegral_const_mul' _ _ h₂]
  rfl

theorem two_fifths : (2/5 : ℝ≥0∞) = ENNReal.ofReal (2/5 : ℝ) := by
  norm_num [ENNReal.ofReal_div_of_pos]

theorem three_fifths : (3/5 : ℝ≥0∞) = ENNReal.ofReal (3/5 : ℝ) := by
  norm_num [ENNReal.ofReal_div_of_pos]

theorem explicit_density {g : Point → ℝ≥0∞} (hg : IsDensity g) :
    IsDensity (explicitSolution g) := by
  have hj := J_aemeasurable 3 hg.1
  constructor
  · exact (hg.1.const_mul _).add (hj.const_mul _)
  · change (∫⁻ p, (3/5 : ℝ≥0∞) * g p + (2/5 : ℝ≥0∞) * J 3 g p ∂μ) = 1
    rw [lintegral_add_left' (hg.1.const_mul _), lintegral_const_mul'' _ hg.1,
      lintegral_const_mul'' _ hj, J_mass 3 hg.1, powerIntegral_zero, hg.2, one_mul]
    simp only [mul_one, two_fifths, three_fifths]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

theorem explicit_eq_of_measurable {g : Point → ℝ≥0∞} (hg : Measurable g) (p : Point) (hp : p.1 ≤ 1) :
    explicitSolution g p =
      (2/3 : ℝ≥0∞) * J (7/3) (explicitSolution g) p + (3/5 : ℝ≥0∞) * g p := by
  rw [J_explicit hg p]
  conv_lhs => rw [explicitSolution, J_resolvent hg p hp]
  have hc : (2/3 : ℝ≥0∞) = ENNReal.ofReal (2/3 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have he : (2/5 : ℝ≥0∞) = (2/3 : ℝ≥0∞) * (3/5 : ℝ≥0∞) := by
    rw [hc, two_fifths, three_fifths, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [he]
  ring

theorem explicit_eq {g : Point → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∀ᵐ p ∂μ, explicitSolution g p =
      (2/3 : ℝ≥0∞) * J (7/3) (explicitSolution g) p + (3/5 : ℝ≥0∞) * g p := by
  have h := explicit_congr hg.ae_eq_mk
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Point)) measurable_simplex,
    h, J_congr (7/3) h, hg.ae_eq_mk] with p hp h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  apply explicit_eq_of_measurable hg.measurable_mk
  rcases hp with ⟨_, hy, hz, hs⟩
  linarith

-- The pointwise minimum of two solutions is a supersolution with mass at most one.
theorem solution_unique {g f₁ f₂ : Point → ℝ≥0∞} (hg : IsDensity g)
    (hf₁ : IsSolution g f₁) (hf₂ : IsSolution g f₂) : f₁ =ᵐ[μ] f₂ := by
  let m : Point → ℝ≥0∞ := fun p => min (f₁ p) (f₂ p)
  have hm : AEMeasurable m μ := hf₁.1.1.min hf₂.1.1
  have h₁ p : m p ≤ f₁ p := min_le_left _ _
  have h₂ p : m p ≤ f₂ p := min_le_right _ _
  let M := ∫⁻ p, m p ∂μ
  have hM : M ≤ 1 := (lintegral_mono h₁).trans_eq hf₁.1.2
  have hMt : M ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hM
  have he : ∀ᵐ p ∂μ, (2/3 : ℝ≥0∞) * J (7/3) m p + (3/5 : ℝ≥0∞) * g p ≤ m p := by
    filter_upwards [hf₁.2, hf₂.2] with p h₁p h₂p
    apply le_min
    · rw [h₁p]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (J_mono h₁ _ _) zero_le) _
    · rw [h₂p]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (J_mono h₂ _ _) zero_le) _
  have hl := lintegral_mono_ae he
  have hj := J_aemeasurable (7/3) hm
  rw [lintegral_add_left' (hj.const_mul _), lintegral_const_mul'' _ hj,
    lintegral_const_mul'' _ hg.1, J_mass (7/3) hm, powerIntegral_two_thirds, hg.2, mul_one] at hl
  change (2/3 : ℝ≥0∞) * ((3/5 : ℝ≥0∞) * M) + (3/5 : ℝ≥0∞) ≤ M at hl
  have hr := ENNReal.toReal_mono hMt hl
  have ht₁ : (2/3 : ℝ≥0∞) * ((3/5 : ℝ≥0∞) * M) ≠ ∞ := by finiteness
  have ht₂ : (3/5 : ℝ≥0∞) ≠ ∞ := by finiteness
  rw [ENNReal.toReal_add ht₁ ht₂] at hr
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div] at hr
  have hMr : 1 ≤ M.toReal := by linarith
  have hM' : 1 ≤ M := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hMt).1 (by simpa using hMr)
  have eq₁ : m =ᵐ[μ] f₁ :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ h₁) hMt hf₁.1.1 (by rw [hf₁.1.2]; exact hM')
  have eq₂ : m =ᵐ[μ] f₂ :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ h₂) hMt hf₂.1.1 (by rw [hf₂.1.2]; exact hM')
  exact eq₁.symm.trans eq₂

end OMA.Mo486333

theorem OMA.solution : type_of% @OMA.S_mo_486333.main := by
  intro g hg
  have hs : OMA.S_mo_486333.IsSolution g (OMA.S_mo_486333.explicitSolution g) :=
    ⟨OMA.Mo486333.explicit_density hg, OMA.Mo486333.explicit_eq hg.1⟩
  exact ⟨hs, fun f hf => OMA.Mo486333.solution_unique hg hf hs⟩
