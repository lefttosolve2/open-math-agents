import OMAStatements.S_mo_304896

open MeasureTheory Set Filter Topology

namespace OMA.P_mo_304896

open OMA.S_mo_304896

private noncomputable def diracProb {X : Type*} [MeasurableSpace X] (x : X) :
    ProbabilityMeasure X :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

private lemma integral_diracProb {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (g : X → ℝ) (x : X) :
    ∫ y, g y ∂(diracProb x : Measure X) = g x :=
  integral_dirac g x

private lemma continuous_diracProb {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    Continuous (diracProb (X := X)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hfun : (fun x : X => ∫ y, g y ∂(diracProb x : Measure X)) = fun x => g x := by
    ext x
    exact integral_diracProb g x
  rw [hfun, integral_diracProb]
  exact g.continuous.continuousAt

private noncomputable def convexCombProb {X : Type*} [MeasurableSpace X]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal t • Measure.dirac x + ENNReal.ofReal (1 - t) • Measure.dirac y, by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
      (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel, ENNReal.ofReal_one]⟩

private lemma integral_convexCombProb {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : X) (g : X → ℝ) :
    ∫ z, g z ∂(convexCombProb t ht0 ht1 x y : Measure X) = t * g x + (1 - t) * g y := by
  change ∫ z, g z ∂(ENNReal.ofReal t • Measure.dirac x +
      ENNReal.ofReal (1 - t) • Measure.dirac y) = _
  have hint1 : Integrable g (ENNReal.ofReal t • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable g (ENNReal.ofReal (1 - t) • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal ht0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), smul_eq_mul, smul_eq_mul]

private lemma isClosed_zero_integral_of_nonneg {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (hnonneg : ∀ x, 0 ≤ f x) (hZ : IsClosed {x | f x = 0}) :
    IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
  let S : Set (ProbabilityMeasure X) := {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0}
  let Z : Set X := {x | f x = 0}
  have hS_iff : ∀ μ : ProbabilityMeasure X, μ ∈ S ↔ (μ : Measure X) Z = 1 := by
    intro μ
    have hint : Integrable f (μ : Measure X) :=
      Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hB x)
    have h1 : (∫ x, f x ∂(μ : Measure X) = 0) ↔ f =ᵐ[(μ : Measure X)] 0 :=
      integral_eq_zero_iff_of_nonneg hnonneg hint
    have h2 : f =ᵐ[(μ : Measure X)] 0 ↔ (μ : Measure X) Zᶜ = 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      rfl
    have h3 : (μ : Measure X) Zᶜ = 0 ↔ (μ : Measure X) Z = 1 := by
      rw [measure_compl hZ.measurableSet (measure_ne_top _ _), measure_univ]
      constructor
      · intro hsub
        have hle : (μ : Measure X) Z ≤ 1 := by
          simpa only [measure_univ] using measure_mono (μ := (μ : Measure X)) (Set.subset_univ Z)
        have hge : 1 ≤ (μ : Measure X) Z := tsub_eq_zero_iff_le.mp hsub
        exact le_antisymm hle hge
      · intro heq
        rw [heq, tsub_self]
    exact h1.trans (h2.trans h3)
  rw [← closure_subset_iff_isClosed]
  intro μ hμ
  rw [mem_closure_iff_clusterPt] at hμ
  let L : Filter (ProbabilityMeasure X) := 𝓝 μ ⊓ 𝓟 S
  have hL_neBot : L.NeBot := hμ
  have hL_tendsto : Tendsto (fun ν : ProbabilityMeasure X => ν) L (𝓝 μ) :=
    tendsto_inf_left tendsto_id
  have hlimsup_le : (L.limsup fun ν : ProbabilityMeasure X => (ν : Measure X) Z) ≤
      (μ : Measure X) Z :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL_tendsto hZ
  have hev : ∀ᶠ ν : ProbabilityMeasure X in L, (ν : Measure X) Z = 1 := by
    refine Filter.mem_inf_of_right ?_
    rw [Filter.mem_principal]
    intro ν hν
    exact (hS_iff ν).mp hν
  have hlimsup_eq : (L.limsup fun ν : ProbabilityMeasure X => (ν : Measure X) Z) = 1 := by
    have hcongr : (L.limsup fun ν : ProbabilityMeasure X => (ν : Measure X) Z) =
        L.limsup (fun _ : ProbabilityMeasure X => (1 : ENNReal)) :=
      Filter.limsup_congr hev
    rw [hcongr, Filter.limsup_const]
  have hge : 1 ≤ (μ : Measure X) Z := by rwa [hlimsup_eq] at hlimsup_le
  have hle : (μ : Measure X) Z ≤ 1 := by
    simpa only [measure_univ] using measure_mono (μ := (μ : Measure X)) (Set.subset_univ Z)
  exact (hS_iff μ).mpr (le_antisymm hle hge)

theorem solution :
    ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (f : X → ℝ), Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      (IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} ↔
        Continuous f ∨
          (((∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)) ∧ IsClosed {x | f x = 0})) := by
  intro X _ _ _ _ f hf ⟨B, hB⟩
  let S : Set (ProbabilityMeasure X) :=
    {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0}
  constructor
  · intro hS
    by_cases hsign : (∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)
    · right
      refine ⟨hsign, ?_⟩
      have hpre : {x : X | f x = 0} = diracProb ⁻¹' S := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, integral_diracProb]
      rw [hpre]
      exact hS.preimage continuous_diracProb
    · left
      push Not at hsign
      obtain ⟨⟨b, hb_neg⟩, ⟨a, ha_pos⟩⟩ := hsign
      rw [continuous_iff_seqContinuous]
      intro u x hu
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfar⟩ := hnot
      have hexists : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ε ≤ dist (f (u m)) (f x) := hfar
      let φ : ℕ → ℕ := Nat.rec (hexists 0).choose fun _ prev => (hexists (prev + 1)).choose
      have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
        have hspec := (hexists (φ n + 1)).choose_spec.1
        change φ n < (hexists (φ n + 1)).choose
        omega
      have hφ_far : ∀ n : ℕ, ε ≤ dist (f (u (φ n))) (f x) := fun n => by
        cases n with
        | zero => exact (hexists 0).choose_spec.2
        | succ n => exact (hexists (φ n + 1)).choose_spec.2
      have hmem_Icc : ∀ n : ℕ, f (u (φ n)) ∈ Set.Icc (-B) B := fun n =>
        abs_le.mp (hB (u (φ n)))
      obtain ⟨L, -, ψ, hψ_strict, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hmem_Icc
      let v : ℕ → X := fun n => u (φ (ψ n))
      have hv_lim : Tendsto v atTop (𝓝 x) :=
        hu.comp (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop)
      have hfv_lim : Tendsto (fun n => f (v n)) atTop (𝓝 L) := hψ_lim
      have hL_eq : L = f x := by
        rcases lt_trichotomy L 0 with hL_neg | rfl | hL_pos
        · let t_raw : ℕ → ℝ := fun n => f a / (f a - f (v n))
          let t : ℕ → ℝ := fun n => max 0 (min 1 (t_raw n))
          have ht0 : ∀ n, 0 ≤ t n := fun n => le_max_left _ _
          have ht1 : ∀ n, t n ≤ 1 := fun n => max_le (by norm_num) (min_le_left _ _)
          let tL : ℝ := f a / (f a - L)
          have htL_den : 0 < f a - L := by linarith
          have htL0 : 0 ≤ tL := div_nonneg ha_pos.le htL_den.le
          have htL1 : tL ≤ 1 := (div_le_one htL_den).mpr (by linarith)
          have ht_raw_lim : Tendsto t_raw atTop (𝓝 tL) :=
            tendsto_const_nhds.div (tendsto_const_nhds.sub hfv_lim) (ne_of_gt htL_den)
          have ht_lim : Tendsto t atTop (𝓝 tL) := by
            have h1 : Tendsto (fun n => max 0 (min 1 (t_raw n))) atTop
                (𝓝 (max 0 (min 1 tL))) :=
              tendsto_const_nhds.max (tendsto_const_nhds.min ht_raw_lim)
            rwa [min_eq_right htL1, max_eq_right htL0] at h1
          let μ : ℕ → ProbabilityMeasure X := fun n => convexCombProb (t n) (ht0 n) (ht1 n) (v n) a
          let μL : ProbabilityMeasure X := convexCombProb tL htL0 htL1 x a
          have hμ_lim : Tendsto μ atTop (𝓝 μL) := by
            rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
            intro g
            simp_rw [μ, μL, integral_convexCombProb]
            exact (ht_lim.mul (g.continuous.tendsto x |>.comp hv_lim)).add
              ((tendsto_const_nhds.sub ht_lim).mul tendsto_const_nhds)
          have hμ_ev : ∀ᶠ n in atTop, μ n ∈ S := by
            filter_upwards [hfv_lim.eventually (gt_mem_nhds hL_neg)] with n hfn_neg
            have hden : 0 < f a - f (v n) := by linarith
            have hr0 : 0 ≤ t_raw n := div_nonneg ha_pos.le hden.le
            have hr1 : t_raw n ≤ 1 := (div_le_one hden).mpr (by linarith)
            have ht_eq : t n = t_raw n := by
              dsimp only [t]
              rw [min_eq_right hr1, max_eq_right hr0]
            show ∫ z, f z ∂(μ n : Measure X) = 0
            rw [integral_convexCombProb, ht_eq]
            dsimp only [t_raw]
            field_simp [ne_of_gt hden]
            ring
          have hμL_mem : μL ∈ S := hS.mem_of_tendsto hμ_lim hμ_ev
          have hint0 : tL * f x + (1 - tL) * f a = 0 := by
            have h := hμL_mem
            change ∫ z, f z ∂(μL : Measure X) = 0 at h
            rwa [integral_convexCombProb] at h
          have hcalc : f a * (f x - L) = 0 := by
            have h1 : tL * f x + (1 - tL) * f a = f a * (f x - L) / (f a - L) := by
              dsimp only [tL]
              field_simp [ne_of_gt htL_den]
              ring
            rw [h1] at hint0
            exact (div_eq_zero_iff.mp hint0).resolve_right (ne_of_gt htL_den)
          have hfx_eq : f x - L = 0 := (mul_eq_zero.mp hcalc).resolve_left (ne_of_gt ha_pos)
          linarith
        · let μ : ℕ → ProbabilityMeasure X := fun n =>
            if h : 0 ≤ f (v n) then
              convexCombProb ((-f b) / (f (v n) - f b))
                (div_nonneg (by linarith) (by linarith))
                ((div_le_one (by linarith)).mpr (by linarith))
                (v n) b
            else
              convexCombProb (f a / (f a - f (v n)))
                (div_nonneg ha_pos.le (by linarith))
                ((div_le_one (by linarith)).mpr (by linarith))
                (v n) a
          have hμ_mem : ∀ n : ℕ, μ n ∈ S := by
            intro n
            show ∫ z, f z ∂(μ n : Measure X) = 0
            dsimp only [μ]
            split_ifs with h
            · rw [integral_convexCombProb]
              have hden : f (v n) - f b ≠ 0 := by linarith
              field_simp [hden]
              ring
            · rw [integral_convexCombProb]
              have hden : f a - f (v n) ≠ 0 := by linarith
              field_simp [hden]
              ring
          have hμ_lim : Tendsto μ atTop (𝓝 (diracProb x)) := by
            rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
            intro g
            rw [integral_diracProb]
            let c : ℝ := min (-f b) (f a)
            have hc_pos : 0 < c := lt_min (by linarith) ha_pos
            have hbound : ∀ n : ℕ,
                |∫ z, g z ∂(μ n : Measure X) - g x| ≤
                  |g (v n) - g x| + (|f (v n)| / c) * (2 * ‖g‖) := by
              intro n
              have hgn : |g (v n)| ≤ ‖g‖ := by
                simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (v n)
              have hga : |g a| ≤ ‖g‖ := by
                simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm a
              have hgb : |g b| ≤ ‖g‖ := by
                simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm b
              dsimp only [μ]
              split_ifs with h
              · rw [integral_convexCombProb]
                set t : ℝ := (-f b) / (f (v n) - f b)
                have hden : 0 < f (v n) - f b := by linarith
                have h1mt : 1 - t = f (v n) / (f (v n) - f b) := by
                  dsimp only [t]; field_simp [ne_of_gt hden]; ring
                have h1mt_nn : 0 ≤ 1 - t := by rw [h1mt]; exact div_nonneg h hden.le
                have h1mt_le : 1 - t ≤ |f (v n)| / c := by
                  rw [h1mt, abs_of_nonneg h]
                  have hc_le : c ≤ f (v n) - f b := by
                    have : c ≤ -f b := min_le_left _ _
                    linarith
                  exact div_le_div_of_nonneg_left h hc_pos hc_le
                have hrew : t * g (v n) + (1 - t) * g b - g x =
                    (g (v n) - g x) + (1 - t) * (g b - g (v n)) := by ring
                rw [hrew]
                calc
                  |(g (v n) - g x) + (1 - t) * (g b - g (v n))|
                      ≤ |g (v n) - g x| + |(1 - t) * (g b - g (v n))| := abs_add_le _ _
                  _ = |g (v n) - g x| + (1 - t) * |g b - g (v n)| := by
                      rw [abs_mul, abs_of_nonneg h1mt_nn]
                  _ ≤ |g (v n) - g x| + (|f (v n)| / c) * (2 * ‖g‖) := by
                      have hdiff : |g b - g (v n)| ≤ 2 * ‖g‖ := by
                        calc
                          |g b - g (v n)| ≤ |g b| + |g (v n)| := abs_sub _ _
                          _ ≤ ‖g‖ + ‖g‖ := add_le_add hgb hgn
                          _ = 2 * ‖g‖ := by ring
                      have hmul : (1 - t) * |g b - g (v n)| ≤ (|f (v n)| / c) * (2 * ‖g‖) :=
                        mul_le_mul h1mt_le hdiff (abs_nonneg _) (div_nonneg (abs_nonneg _) hc_pos.le)
                      linarith
              · rw [integral_convexCombProb]
                set t : ℝ := f a / (f a - f (v n))
                have hneg : f (v n) < 0 := lt_of_not_ge h
                have hden : 0 < f a - f (v n) := by linarith
                have h1mt : 1 - t = (-f (v n)) / (f a - f (v n)) := by
                  dsimp only [t]; field_simp [ne_of_gt hden]; ring
                have h1mt_nn : 0 ≤ 1 - t := by
                  rw [h1mt]; exact div_nonneg (by linarith) hden.le
                have h1mt_le : 1 - t ≤ |f (v n)| / c := by
                  rw [h1mt, abs_of_neg hneg]
                  have hc_le : c ≤ f a - f (v n) := by
                    have : c ≤ f a := min_le_right _ _
                    linarith
                  exact div_le_div_of_nonneg_left (by linarith) hc_pos hc_le
                have hrew : t * g (v n) + (1 - t) * g a - g x =
                    (g (v n) - g x) + (1 - t) * (g a - g (v n)) := by ring
                rw [hrew]
                calc
                  |(g (v n) - g x) + (1 - t) * (g a - g (v n))|
                      ≤ |g (v n) - g x| + |(1 - t) * (g a - g (v n))| := abs_add_le _ _
                  _ = |g (v n) - g x| + (1 - t) * |g a - g (v n)| := by
                      rw [abs_mul, abs_of_nonneg h1mt_nn]
                  _ ≤ |g (v n) - g x| + (|f (v n)| / c) * (2 * ‖g‖) := by
                      have hdiff : |g a - g (v n)| ≤ 2 * ‖g‖ := by
                        calc
                          |g a - g (v n)| ≤ |g a| + |g (v n)| := abs_sub _ _
                          _ ≤ ‖g‖ + ‖g‖ := add_le_add hga hgn
                          _ = 2 * ‖g‖ := by ring
                      have hmul : (1 - t) * |g a - g (v n)| ≤ (|f (v n)| / c) * (2 * ‖g‖) :=
                        mul_le_mul h1mt_le hdiff (abs_nonneg _) (div_nonneg (abs_nonneg _) hc_pos.le)
                      linarith
            have hrhs_lim : Tendsto
                (fun n => |g (v n) - g x| + (|f (v n)| / c) * (2 * ‖g‖)) atTop (𝓝 0) := by
              have h1 : Tendsto (fun n => |g (v n) - g x|) atTop (𝓝 0) := by
                have hg_lim : Tendsto (fun n => g (v n)) atTop (𝓝 (g x)) :=
                  (g.continuous.tendsto x).comp hv_lim
                have hsub : Tendsto (fun n => g (v n) - g x) atTop (𝓝 (g x - g x)) :=
                  hg_lim.sub tendsto_const_nhds
                simpa only [sub_self, abs_zero] using hsub.abs
              have h2 : Tendsto (fun n => (|f (v n)| / c) * (2 * ‖g‖)) atTop (𝓝 0) := by
                have := ((hfv_lim.abs.div_const c).mul_const (2 * ‖g‖))
                simpa only [abs_zero, zero_div, zero_mul] using this
              simpa only [add_zero] using h1.add h2
            rw [tendsto_iff_norm_sub_tendsto_zero]
            refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hrhs_lim
            rw [Real.norm_eq_abs]
            exact hbound n
          have hdirac_mem : diracProb x ∈ S :=
            hS.mem_of_tendsto hμ_lim (Eventually.of_forall hμ_mem)
          have hfx0 : f x = 0 := by
            have h := hdirac_mem
            change ∫ z, f z ∂(diracProb x : Measure X) = 0 at h
            rwa [integral_diracProb] at h
          exact hfx0.symm
        · let t_raw : ℕ → ℝ := fun n => (-f b) / (f (v n) - f b)
          let t : ℕ → ℝ := fun n => max 0 (min 1 (t_raw n))
          have ht0 : ∀ n, 0 ≤ t n := fun n => le_max_left _ _
          have ht1 : ∀ n, t n ≤ 1 := fun n => max_le (by norm_num) (min_le_left _ _)
          let tL : ℝ := (-f b) / (L - f b)
          have htL_den : 0 < L - f b := by linarith
          have htL0 : 0 ≤ tL := div_nonneg (by linarith) htL_den.le
          have htL1 : tL ≤ 1 := (div_le_one htL_den).mpr (by linarith)
          have ht_raw_lim : Tendsto t_raw atTop (𝓝 tL) :=
            tendsto_const_nhds.div (hfv_lim.sub tendsto_const_nhds) (ne_of_gt htL_den)
          have ht_lim : Tendsto t atTop (𝓝 tL) := by
            have h1 : Tendsto (fun n => max 0 (min 1 (t_raw n))) atTop
                (𝓝 (max 0 (min 1 tL))) :=
              tendsto_const_nhds.max (tendsto_const_nhds.min ht_raw_lim)
            rwa [min_eq_right htL1, max_eq_right htL0] at h1
          let μ : ℕ → ProbabilityMeasure X := fun n => convexCombProb (t n) (ht0 n) (ht1 n) (v n) b
          let μL : ProbabilityMeasure X := convexCombProb tL htL0 htL1 x b
          have hμ_lim : Tendsto μ atTop (𝓝 μL) := by
            rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
            intro g
            simp_rw [μ, μL, integral_convexCombProb]
            exact (ht_lim.mul (g.continuous.tendsto x |>.comp hv_lim)).add
              ((tendsto_const_nhds.sub ht_lim).mul tendsto_const_nhds)
          have hμ_ev : ∀ᶠ n in atTop, μ n ∈ S := by
            filter_upwards [hfv_lim.eventually (lt_mem_nhds hL_pos)] with n hfn_pos
            have hden : 0 < f (v n) - f b := by linarith
            have hr0 : 0 ≤ t_raw n := div_nonneg (by linarith) hden.le
            have hr1 : t_raw n ≤ 1 := (div_le_one hden).mpr (by linarith)
            have ht_eq : t n = t_raw n := by
              dsimp only [t]
              rw [min_eq_right hr1, max_eq_right hr0]
            show ∫ z, f z ∂(μ n : Measure X) = 0
            rw [integral_convexCombProb, ht_eq]
            dsimp only [t_raw]
            field_simp [ne_of_gt hden]
            ring
          have hμL_mem : μL ∈ S := hS.mem_of_tendsto hμ_lim hμ_ev
          have hint0 : tL * f x + (1 - tL) * f b = 0 := by
            have h := hμL_mem
            change ∫ z, f z ∂(μL : Measure X) = 0 at h
            rwa [integral_convexCombProb] at h
          have hcalc : (-f b) * (f x - L) = 0 := by
            have h1 : tL * f x + (1 - tL) * f b = (-f b) * (f x - L) / (L - f b) := by
              dsimp only [tL]
              field_simp [ne_of_gt htL_den]
              ring
            rw [h1] at hint0
            exact (div_eq_zero_iff.mp hint0).resolve_right (ne_of_gt htL_den)
          have hfx_eq : f x - L = 0 := (mul_eq_zero.mp hcalc).resolve_left (by linarith)
          linarith
      have hdist_lim : Tendsto (fun n => dist (f (v n)) (f x)) atTop (𝓝 (dist L (f x))) :=
        hfv_lim.dist tendsto_const_nhds
      have hdist_ge : ε ≤ dist L (f x) :=
        ge_of_tendsto' hdist_lim fun n => hφ_far (ψ n)
      rw [hL_eq, dist_self] at hdist_ge
      linarith
  · rintro (hf_cont | ⟨hnonneg | hnonpos, hZ⟩)
    · let g : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf_cont⟩
      have hcont_int : Continuous fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X) := by
        rw [continuous_iff_continuousAt]
        intro μ
        exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) g
      have hpre : S = (fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) ⁻¹' {0} := by
        ext μ
        simp [S]
      change IsClosed S
      rw [hpre]
      exact isClosed_singleton.preimage hcont_int
    · exact isClosed_zero_integral_of_nonneg f hf B hB hnonneg hZ
    · have hS_neg : S = {μ : ProbabilityMeasure X | ∫ x, (-f x) ∂(μ : Measure X) = 0} := by
        ext μ
        simp only [S, Set.mem_ofPred_eq, integral_neg, neg_eq_zero]
      have hZ_neg : IsClosed {x : X | -f x = 0} := by
        have : {x : X | -f x = 0} = {x : X | f x = 0} := by ext x; simp
        rwa [this]
      change IsClosed S
      rw [hS_neg]
      exact isClosed_zero_integral_of_nonneg (fun x => -f x) hf.neg B
        (fun x => by rw [abs_neg]; exact hB x) (fun x => neg_nonneg.mpr (hnonpos x)) hZ_neg

end OMA.P_mo_304896

theorem OMA.solution : type_of% @OMA.S_mo_304896.main := OMA.P_mo_304896.solution
