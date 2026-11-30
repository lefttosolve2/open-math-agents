import OMAStatements.S_mo_463186
import Mathlib

/-!
# Proof of `mo-463186`

Proves that for every `a > 0` with `a ≠ 1` and every `d > 0`, no constant `c` independent of `n`
satisfies `∑ᵢ R_a(μⁱ ‖ νⁱ) ≤ c * R_a(μ ‖ ∏ᵢ νⁱ)` for all `n ≥ 1`, product probability measures
`∏ᵢ νⁱ` on `(ℝ^d)^n`, and joint laws `μ ≪ ∏ᵢ νⁱ`:
- For `0 < a < 1`, take two-point marginals `ν₀ = (1 - ε) δ_{p₀} + ε δ_{p₁}` and
  `μ = (1/2) ∏ᵢ ν₀ + (1/2) δ_{(p₁,…,p₁)}`. Then `R_a(μ ‖ ∏ᵢ ν₀) ≤ (a/(1-a)) log 2` uniformly in `n`,
  while every marginal `R_a(μⁱ ‖ ν₀)` is bounded below by a fixed `δ > 0` for small `ε`.
- For `a > 1`, take `ν₀ = (1 - ε) δ_{p₀} + ε δ_{p₁}` and `μ = (1/n) ∑ₖ δ_{e_k}` where `e_k` has
  `p₁` only at coordinate `k`. As `ε → 0⁺`, `R_a(μ ‖ ∏ᵢ ν₀) = log(1/ε) + O_n(1)` whereas
  `∑ᵢ R_a(μⁱ ‖ ν₀) ≥ n log(1/ε) - O_n(1)`, making the ratio approach `n`.
-/

namespace OMA.P_mo_463186

open OMA.S_mo_463186 MeasureTheory
open scoped ENNReal BigOperators Classical

private lemma withDensity_const_add_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (π : Measure α) (c d : ℝ≥0∞) (x₀ : α) (f : α → ℝ≥0∞)
    (hf : ∀ x, f x = c + Set.indicator {x₀} (fun _ => d) x) :
    π.withDensity f = c • π + (d * π {x₀}) • Measure.dirac x₀ := by
  have hfun : f = fun x => c + Set.indicator {x₀} (fun _ => d) x := funext hf
  rw [hfun]
  ext s hs
  rw [withDensity_apply _ hs, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hs]
  have h1 : Measurable (fun _ : α => c) := measurable_const
  rw [lintegral_add_left h1, lintegral_const, Measure.restrict_apply_univ, smul_eq_mul]
  congr 1
  rw [lintegral_indicator (measurableSet_singleton x₀), lintegral_const,
    Measure.restrict_restrict (measurableSet_singleton x₀), Set.inter_comm]
  by_cases hx : x₀ ∈ s
  · have hinter : s ∩ {x₀} = {x₀} := by ext y; simp [hx]
    rw [hinter]
    simp [hx, smul_eq_mul]
  · have hinter : s ∩ {x₀} = ∅ := by ext y; simp [hx]
    rw [hinter]
    simp [hx]

private lemma withDensity_twoPoint {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p₀ p₁ : α} (w₀ w₁ : ℝ≥0∞) (g : α → ℝ≥0∞) (hg : Measurable g) :
    (w₀ • Measure.dirac p₀ + w₁ • Measure.dirac p₁).withDensity g =
      (w₀ * g p₀) • Measure.dirac p₀ + (w₁ * g p₁) • Measure.dirac p₁ := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  rw [← lintegral_indicator hs, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (hg.indicator hs), lintegral_dirac' _ (hg.indicator hs)]
  congr 1
  · by_cases h0 : p₀ ∈ s
    · simp [Set.indicator_of_mem h0, smul_eq_mul]
    · simp [Set.indicator_of_notMem h0]
  · by_cases h1 : p₁ ∈ s
    · simp [Set.indicator_of_mem h1, smul_eq_mul]
    · simp [Set.indicator_of_notMem h1]

private lemma integral_twoPoint {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p₀ p₁ : α) {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (h : α → ℝ) :
    ∫ y, h y ∂(ENNReal.ofReal w₀ • Measure.dirac p₀ + ENNReal.ofReal w₁ • Measure.dirac p₁) =
      w₀ * h p₀ + w₁ * h p₁ := by
  have hint0 : Integrable h (ENNReal.ofReal w₀ • Measure.dirac p₀) :=
    (integrable_dirac (a := p₀) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint1 : Integrable h (ENNReal.ofReal w₁ • Measure.dirac p₁) :=
    (integrable_dirac (a := p₁) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁,
    smul_eq_mul, smul_eq_mul]

private lemma withDensity_finset_indicator {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Measure α) (e : ι → α) (he : Function.Injective e) (c : ℝ≥0∞) (f : α → ℝ≥0∞)
    (hf : ∀ x, f x = ∑ k : ι, Set.indicator {e k} (fun _ => c) x) :
    π.withDensity f = ∑ k : ι, (c * π {e k}) • Measure.dirac (e k) := by
  have hfn : f = fun x => ∑ k : ι, Set.indicator {e k} (fun _ => c) x := funext hf
  rw [hfn]
  ext s hs
  rw [withDensity_apply _ hs, Measure.finset_sum_apply]
  rw [lintegral_finset_sum _ (fun k _ => measurable_const.indicator (measurableSet_singleton (e k)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_indicator (measurableSet_singleton (e k)), lintegral_const,
    Measure.restrict_restrict (measurableSet_singleton (e k)), Set.inter_comm,
    Measure.smul_apply, Measure.dirac_apply' _ hs]
  by_cases hk : e k ∈ s
  · have hinter : s ∩ {e k} = {e k} := by ext y; simp [hk]
    rw [hinter]
    simp [hk, smul_eq_mul]
  · have hinter : s ∩ {e k} = ∅ := by ext y; simp [hk]
    rw [hinter]
    simp [hk]

private lemma pi_singleton_eval {n d : ℕ}
    (ν₀ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν₀]
    (x : Fin n → Fin d → ℝ) :
    Measure.pi (fun _ : Fin n => ν₀) {x} = ∏ i : Fin n, ν₀ {x i} := by
  have hset : ({x} : Set (Fin n → Fin d → ℝ)) = Set.univ.pi (fun i => {x i}) := by
    ext y
    simp [funext_iff]
  rw [hset, Measure.pi_pi]

private lemma case_lt_one (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (d : ℕ) (hd : 0 < d) (c : ℝ) :
    ¬ ∀ (n : ℕ), 0 < n →
      ∀ (ν : Fin n → Measure (Fin d → ℝ)) (μ : Measure (Fin n → Fin d → ℝ)),
        (∀ i, IsProbabilityMeasure (ν i)) →
        IsProbabilityMeasure μ →
        μ ≪ Measure.pi ν →
        (∀ i, μ.map (fun x => x i) ≪ ν i) →
        ∑ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) ≤
          c * renyiDiv a μ (Measure.pi ν) := by
  intro hc
  let p₀ : Fin d → ℝ := fun _ => 0
  let p₁ : Fin d → ℝ := fun _ => 1
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    have := congrFun h ⟨0, hd⟩
    simp [p₀, p₁] at this
  have hhalf_lt : (1 / 2 : ℝ) ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha0
  have h1ma : 0 < 1 - a := by linarith
  have hgap : 0 < (1 - (1 / 2 : ℝ) ^ a) / 2 := by linarith
  let ε : ℝ := min (1 / 2) (((1 - (1 / 2 : ℝ) ^ a) / 2) ^ (1 / (1 - a)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos hgap _)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_one : ε < 1 := by linarith
  have hε_pow : ε ^ (1 - a) ≤ (1 - (1 / 2 : ℝ) ^ a) / 2 := by
    have h1 : ε ≤ ((1 - (1 / 2 : ℝ) ^ a) / 2) ^ (1 / (1 - a)) := min_le_right _ _
    have h2 := Real.rpow_le_rpow (le_of_lt hε_pos) h1 (le_of_lt h1ma)
    rw [← Real.rpow_mul (le_of_lt hgap), one_div_mul_cancel (ne_of_gt h1ma), Real.rpow_one] at h2
    exact h2
  let M_target : ℝ := (1 + (1 / 2 : ℝ) ^ a) / 2
  have hM_pos : 0 < M_target := by positivity
  have hM_lt_one : M_target < 1 := by dsimp [M_target]; linarith
  let δ : ℝ := (1 - a)⁻¹ * (-Real.log M_target)
  have hδ_pos : 0 < δ := mul_pos (inv_pos.mpr h1ma) (neg_pos.mpr (Real.log_neg hM_pos hM_lt_one))
  let B : ℝ := max (c * (a / (1 - a) * Real.log 2)) 0
  obtain ⟨n, hn⟩ := exists_nat_gt (B / δ)
  let N : ℕ := max n 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right n 1)
  have hN_gt : B < (N : ℝ) * δ := by
    have h1 : B / δ < (N : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast le_max_left n 1)
    exact (div_lt_iff₀ hδ_pos).mp h1
  let ν₀ : Measure (Fin d → ℝ) :=
    ENNReal.ofReal (1 - ε) • Measure.dirac p₀ + ENNReal.ofReal ε • Measure.dirac p₁
  haveI hν₀_prob : IsProbabilityMeasure ν₀ := by
    constructor
    simp only [ν₀, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) (le_of_lt hε_pos)]
    norm_num
  let ν : Fin N → Measure (Fin d → ℝ) := fun _ => ν₀
  let π : Measure (Fin N → Fin d → ℝ) := Measure.pi ν
  let allOne : Fin N → Fin d → ℝ := fun _ => p₁
  have hπ_allOne : π {allOne} = (ENNReal.ofReal ε) ^ N := by
    rw [pi_singleton_eval]
    have hval : ν₀ {p₁} = ENNReal.ofReal ε := by
      simp [ν₀, Measure.dirac_apply' _ (measurableSet_singleton p₁), hp_ne.symm]
    simp [allOne, hval]
  have hεN_pos : (0 : ℝ≥0∞) < (ENNReal.ofReal ε) ^ N :=
    ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hε_pos) N
  have hεN_ne_top : (ENNReal.ofReal ε) ^ N ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let f : (Fin N → Fin d → ℝ) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (1 / 2) +
      if x = allOne then ENNReal.ofReal (1 / 2) / (ENNReal.ofReal ε) ^ N else 0
  have hf_meas : Measurable f := by
    have hfun : f = fun x => ENNReal.ofReal (1 / 2) +
        Set.indicator {allOne} (fun _ => ENNReal.ofReal (1 / 2) / (ENNReal.ofReal ε) ^ N) x := by
      ext x; simp [f, Set.indicator]
    rw [hfun]
    exact measurable_const.add
      (Measurable.indicator (measurable_const : Measurable (fun _ : Fin N → Fin d → ℝ =>
        ENNReal.ofReal (1 / 2) / (ENNReal.ofReal ε) ^ N)) (measurableSet_singleton allOne))
  let μ : Measure (Fin N → Fin d → ℝ) := π.withDensity f
  have hμ_eq : μ = ENNReal.ofReal (1 / 2) • π + ENNReal.ofReal (1 / 2) • Measure.dirac allOne := by
    have hwd := withDensity_const_add_dirac π (ENNReal.ofReal (1 / 2))
      (ENNReal.ofReal (1 / 2) / (ENNReal.ofReal ε) ^ N) allOne f (fun x => by simp [f, Set.indicator])
    rw [hπ_allOne, ENNReal.div_mul_cancel hεN_pos.ne' hεN_ne_top] at hwd
    exact hwd
  haveI hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ_eq]
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hμ_ac : μ ≪ π := withDensity_absolutelyContinuous π f
  let g : (Fin d → ℝ) → ℝ≥0∞ :=
    fun y => if y = p₀ then ENNReal.ofReal (1 / 2) else ENNReal.ofReal ((1 + ε) / (2 * ε))
  have hg_meas : Measurable g := by
    have hfun : g = fun y => Set.indicator {p₀} (fun _ => ENNReal.ofReal (1 / 2)) y +
        Set.indicator ({p₀}ᶜ) (fun _ => ENNReal.ofReal ((1 + ε) / (2 * ε))) y := by
      ext y; by_cases h : y = p₀ <;> simp [g, Set.indicator, h]
    rw [hfun]
    exact (measurable_const.indicator (measurableSet_singleton p₀)).add
      (measurable_const.indicator (measurableSet_singleton p₀).compl)
  have hmarg_eq : ∀ i : Fin N, μ.map (fun x => x i) = ν₀.withDensity g := by
    intro i
    have hmeval : Measurable (fun x : Fin N → Fin d → ℝ => x i) := measurable_pi_apply i
    have hmap_eq : μ.map (fun x => x i) =
        ENNReal.ofReal (1 / 2) • ν₀ + ENNReal.ofReal (1 / 2) • Measure.dirac p₁ := by
      ext s hs
      have hpi_map : π.map (fun x => x i) = ν₀ := (MeasureTheory.measurePreserving_eval ν i).map_eq
      rw [hμ_eq, Measure.map_apply hmeval hs, Measure.add_apply, Measure.smul_apply,
        Measure.smul_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        ← Measure.map_apply hmeval hs, hpi_map, Measure.dirac_apply' _ (hmeval hs),
        Measure.dirac_apply' _ hs]
      rfl
    rw [hmap_eq]
    have hwd := withDensity_twoPoint (p₀ := p₀) (p₁ := p₁) (ENNReal.ofReal (1 - ε)) (ENNReal.ofReal ε) g hg_meas
    change _ = (ENNReal.ofReal (1 - ε) • Measure.dirac p₀ + ENNReal.ofReal ε • Measure.dirac p₁).withDensity g
    rw [hwd]
    simp only [g, if_pos rfl, if_neg hp_ne.symm, ν₀, smul_add, smul_smul, add_assoc]
    congr 1
    · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
      congr 2; ring
    · rw [← add_smul, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (le_of_lt hε_pos)]
      congr 2
      field_simp [ne_of_gt hε_pos]
      ring
  have hmarg_ac : ∀ i : Fin N, μ.map (fun x => x i) ≪ ν i := by
    intro i
    rw [hmarg_eq i]
    exact withDensity_absolutelyContinuous ν₀ g
  -- Upper bound on joint Rényi divergence: `R_a(μ ‖ π) ≤ (a / (1 - a)) * log 2`
  have hjoint_le : renyiDiv a μ π ≤ a / (1 - a) * Real.log 2 := by
    unfold renyiDiv
    have hrn : μ.rnDeriv π =ᵐ[π] f := Measure.rnDeriv_withDensity π hf_meas
    have hint_eq : ∫ x, (μ.rnDeriv π x).toReal ^ a ∂π = ∫ x, (f x).toReal ^ a ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [hrn] with x hx
      rw [hx]
    rw [hint_eq]
    have hf_ge : ∀ x, (1 / 2 : ℝ) ≤ (f x).toReal := by
      intro x
      dsimp [f]
      have hne_top : (if x = allOne then ENNReal.ofReal (1 / 2) / (ENNReal.ofReal ε) ^ N else 0) ≠ ⊤ := by
        split_ifs
        · exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hεN_pos.ne'
        · exact ENNReal.zero_ne_top
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hne_top, ENNReal.toReal_ofReal (by norm_num)]
      linarith [ENNReal.toReal_nonneg (a := if x = allOne then ENNReal.ofReal (1 / 2) / (ENNReal.ofReal ε) ^ N else 0)]
    have hf_le_const : ∀ x, ‖(f x).toReal ^ a‖ ≤
        (1 / 2 + (1 / 2) / ε ^ N) ^ a := by
      intro x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg a)]
      refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (le_of_lt ha0)
      dsimp [f]
      split_ifs
      · rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top hεN_pos.ne'),
          ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_div, ENNReal.toReal_ofReal (by norm_num),
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hε_pos)]
      · rw [add_zero, ENNReal.toReal_ofReal (by norm_num)]
        have : (0 : ℝ) ≤ (1 / 2) / ε ^ N := by positivity
        linarith
    have hint_f : Integrable (fun x => (f x).toReal ^ a) π := by
      refine Integrable.of_bound ?_ ((1 / 2 + (1 / 2) / ε ^ N) ^ a) (Filter.Eventually.of_forall hf_le_const)
      exact (hf_meas.ennreal_toReal.pow_const a).aestronglyMeasurable
    have hint_ge : (1 / 2 : ℝ) ^ a ≤ ∫ x, (f x).toReal ^ a ∂π := by
      have hconst_int : ∫ _ : Fin N → Fin d → ℝ, (1 / 2 : ℝ) ^ a ∂π = (1 / 2 : ℝ) ^ a := by
        simp
      rw [← hconst_int]
      refine integral_mono (integrable_const _) hint_f fun x => ?_
      exact Real.rpow_le_rpow (by norm_num) (hf_ge x) (le_of_lt ha0)
    have hlog_ge : Real.log ((1 / 2 : ℝ) ^ a) ≤ Real.log (∫ x, (f x).toReal ^ a ∂π) :=
      Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) a) hint_ge
    have hneg_inv : (a - 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have h1 := mul_le_mul_of_nonpos_left hlog_ge (le_of_lt hneg_inv)
    have hrhs : (a - 1)⁻¹ * Real.log ((1 / 2 : ℝ) ^ a) = a / (1 - a) * Real.log 2 := by
      rw [Real.log_rpow (by norm_num), one_div, Real.log_inv]
      have hne1 : a - 1 ≠ 0 := by linarith
      have hne2 : 1 - a ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    linarith
  -- Also note `0 ≤ renyiDiv a μ π` (or handle `c ≤ 0` trivially via `B ≥ 0`!)
  -- Wait: if `c < 0`, `c * renyiDiv` could be positive ONLY if `renyiDiv < 0`!
  -- Prove `0 ≤ renyiDiv a μ π` via Jensen / concavity of `t ↦ t^a`, OR just observe:
  -- `∫ (f x)^a dπ ≤ (∫ f x dπ)^a = 1` by Hölder/Jensen! Let's prove `∫ (f x)^a dπ ≤ 1` in 3 lines using `t^a ≤ a * t + (1 - a)` (Young's inequality!)!
  have hjoint_nonneg : 0 ≤ renyiDiv a μ π := by
    unfold renyiDiv
    have hrn : μ.rnDeriv π =ᵐ[π] f := Measure.rnDeriv_withDensity π hf_meas
    have hint_eq : ∫ x, (μ.rnDeriv π x).toReal ^ a ∂π = ∫ x, (f x).toReal ^ a ∂π :=
      integral_congr_ae (by filter_upwards [hrn] with x hx; rw [hx])
    rw [hint_eq]
    have hyoung : ∀ t : ℝ, 0 ≤ t → t ^ a ≤ a * t + (1 - a) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; rw [Real.zero_rpow (ne_of_gt ha0)]; linarith
      · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have h1 := Real.geom_mean_le_arith_mean2_weighted (le_of_lt ha0) (le_of_lt h1ma)
          (le_of_lt htp) zero_le_one (by ring)
        simpa [Real.one_rpow] using h1
    have hf_le_const : ∀ x, ‖(f x).toReal‖ ≤ 1 / 2 + (1 / 2) / ε ^ N := by
      intro x
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      dsimp [f]
      split_ifs
      · rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top hεN_pos.ne'),
          ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_div, ENNReal.toReal_ofReal (by norm_num),
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hε_pos)]
      · rw [add_zero, ENNReal.toReal_ofReal (by norm_num)]
        have : (0 : ℝ) ≤ (1 / 2) / ε ^ N := by positivity
        linarith
    have hint_f1 : Integrable (fun x => (f x).toReal) π :=
      Integrable.of_bound hf_meas.ennreal_toReal.aestronglyMeasurable _ (Filter.Eventually.of_forall hf_le_const)
    have hint_fa : Integrable (fun x => (f x).toReal ^ a) π := by
      refine Integrable.of_bound (hf_meas.ennreal_toReal.pow_const a).aestronglyMeasurable
        ((1 / 2 + (1 / 2) / ε ^ N) ^ a) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg a)]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg (by simpa [Real.norm_of_nonneg ENNReal.toReal_nonneg] using hf_le_const x) (le_of_lt ha0)
    have hint_f_eq_one : ∫ x, (f x).toReal ∂π = 1 := by
      have hne_top : ∀ x, f x ≠ ⊤ := by
        intro x; dsimp [f]
        refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ?_⟩
        split_ifs
        · exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hεN_pos.ne'
        · exact ENNReal.zero_ne_top
      have hl : ∫⁻ x, f x ∂π = 1 := by
        have := withDensity_apply f MeasurableSet.univ (μ := π)
        rw [Measure.restrict_univ] at this
        have hmu1 : μ Set.univ = 1 := measure_univ
        rw [← this]; exact hmu1
      rw [← ENNReal.toReal_one, ← hl]
      exact integral_toReal hf_meas.aemeasurable (ae_of_all π fun x => lt_top_iff_ne_top.mpr (hne_top x))
    have hint_le_one : ∫ x, (f x).toReal ^ a ∂π ≤ 1 := by
      have h1 := integral_mono hint_fa ((hint_f1.const_mul a).add (integrable_const (1 - a)))
        (fun x => hyoung (f x).toReal ENNReal.toReal_nonneg)
      dsimp only [Pi.add_apply] at h1
      rw [integral_add (hint_f1.const_mul a) (integrable_const (1 - a)), integral_const_mul,
        hint_f_eq_one, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul] at h1
      linarith
    have hint_pos : 0 < ∫ x, (f x).toReal ^ a ∂π := by
      have hge : (1 / 2 : ℝ) ^ a ≤ ∫ x, (f x).toReal ^ a ∂π := by
        have hconst_int : ∫ _ : Fin N → Fin d → ℝ, (1 / 2 : ℝ) ^ a ∂π = (1 / 2 : ℝ) ^ a := by simp
        rw [← hconst_int]
        refine integral_mono (integrable_const _) hint_fa fun x => ?_
        refine Real.rpow_le_rpow (by norm_num) ?_ (le_of_lt ha0)
        dsimp [f]
        have hne_top : (if x = allOne then ENNReal.ofReal (1 / 2) / (ENNReal.ofReal ε) ^ N else 0) ≠ ⊤ := by
          split_ifs
          · exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hεN_pos.ne'
          · exact ENNReal.zero_ne_top
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hne_top, ENNReal.toReal_ofReal (by norm_num)]
        linarith [ENNReal.toReal_nonneg (a := if x = allOne then ENNReal.ofReal (1 / 2) / (ENNReal.ofReal ε) ^ N else 0)]
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) a) hge
    have hlog_nonpos : Real.log (∫ x, (f x).toReal ^ a ∂π) ≤ 0 :=
      Real.log_nonpos (le_of_lt hint_pos) hint_le_one
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt (inv_lt_zero.mpr (by linarith))) hlog_nonpos
  -- Lower bound on each marginal Rényi divergence: `δ ≤ renyiDiv a (μ.map eval i) ν₀`
  have hmarg_ge : ∀ i : Fin N, δ ≤ renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    intro i
    dsimp [ν]
    rw [hmarg_eq i]
    unfold renyiDiv
    have hrn := Measure.rnDeriv_withDensity ν₀ hg_meas
    have hint_eq : ∫ y, ((ν₀.withDensity g).rnDeriv ν₀ y).toReal ^ a ∂ν₀ =
        ∫ y, (g y).toReal ^ a ∂ν₀ :=
      integral_congr_ae (by filter_upwards [hrn] with y hy; rw [hy])
    rw [hint_eq]
    have hval : ∫ y, (g y).toReal ^ a ∂ν₀ =
        (1 - ε) * (1 / 2 : ℝ) ^ a + ε * ((1 + ε) / (2 * ε)) ^ a := by
      rw [integral_twoPoint p₀ p₁ (by linarith) (le_of_lt hε_pos)]
      simp [g, hp_ne.symm, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 + ε) / (2 * ε))]
    rw [hval]
    have hterm2 : ε * ((1 + ε) / (2 * ε)) ^ a ≤ ε ^ (1 - a) := by
      have hrewrite : (1 + ε) / (2 * ε) = ((1 + ε) / 2) / ε := by ring
      have hdiv : ε * (((1 + ε) / 2) / ε) ^ a = ε ^ (1 - a) * ((1 + ε) / 2) ^ a := by
        rw [Real.div_rpow (by linarith) (le_of_lt hε_pos), Real.rpow_sub hε_pos, Real.rpow_one]
        ring
      rw [hrewrite, hdiv]
      have hpow_le : ((1 + ε) / 2) ^ a ≤ 1 :=
        Real.rpow_le_one (by linarith) (by linarith) (le_of_lt ha0)
      calc ε ^ (1 - a) * ((1 + ε) / 2) ^ a
          ≤ ε ^ (1 - a) * 1 := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (le_of_lt hε_pos) _)
        _ = ε ^ (1 - a) := mul_one _
    have hterm1 : (1 - ε) * (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ a := by
      have : 0 ≤ ε * (1 / 2 : ℝ) ^ a := by positivity
      linarith
    have hsum_le : (1 - ε) * (1 / 2 : ℝ) ^ a + ε * ((1 + ε) / (2 * ε)) ^ a ≤ M_target := by
      dsimp [M_target]
      linarith
    have hsum_pos : 0 < (1 - ε) * (1 / 2 : ℝ) ^ a + ε * ((1 + ε) / (2 * ε)) ^ a := by positivity
    have hlog_le := Real.log_le_log hsum_pos hsum_le
    have hneg_inv : (a - 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have hmul := mul_le_mul_of_nonpos_left hlog_le (le_of_lt hneg_inv)
    have hδ_eq : (a - 1)⁻¹ * Real.log M_target = δ := by
      dsimp [δ]
      have h1 : a - 1 = -(1 - a) := by ring
      rw [h1, inv_neg, neg_mul, mul_neg]
    linarith
  have hmain := hc N hN_pos ν μ (fun _ => hν₀_prob) hμ_prob hμ_ac hmarg_ac
  have hlhs : (N : ℝ) * δ ≤ ∑ i : Fin N, renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hmarg_ge i
    simpa using this
  have hrhs : c * renyiDiv a μ π ≤ B := by
    by_cases hc0 : 0 ≤ c
    · exact le_trans (mul_le_mul_of_nonneg_left hjoint_le hc0) (le_max_left _ _)
    · have : c * renyiDiv a μ π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hc0)) hjoint_nonneg
      exact le_trans this (le_max_right _ _)
  linarith

private lemma case_gt_one (a : ℝ) (ha1 : 1 < a) (d : ℕ) (hd : 0 < d) (c : ℝ) :
    ¬ ∀ (n : ℕ), 0 < n →
      ∀ (ν : Fin n → Measure (Fin d → ℝ)) (μ : Measure (Fin n → Fin d → ℝ)),
        (∀ i, IsProbabilityMeasure (ν i)) →
        IsProbabilityMeasure μ →
        μ ≪ Measure.pi ν →
        (∀ i, μ.map (fun x => x i) ≪ ν i) →
        ∑ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) ≤
          c * renyiDiv a μ (Measure.pi ν) := by
  intro hc
  let p₀ : Fin d → ℝ := fun _ => 0
  let p₁ : Fin d → ℝ := fun _ => 1
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    have := congrFun h ⟨0, hd⟩
    simp [p₀, p₁] at this
  have ha0 : 0 < a := by linarith
  have ha1_pos : 0 < a - 1 := by linarith
  let cpos : ℝ := max c 0
  have hcpos_nn : 0 ≤ cpos := le_max_right c 0
  obtain ⟨n, hn⟩ := exists_nat_gt (cpos + 1)
  let N : ℕ := max n 2
  have hN_ge2 : 2 ≤ N := le_max_right n 2
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_gt : cpos + 1 < (N : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast le_max_left n 2)
  let M : ℝ := max (Real.log (N : ℝ) + 1)
    (cpos * (N : ℝ) * Real.log 2 + (N : ℝ) * (a / (a - 1)) * Real.log (N : ℝ) + 2)
  have hM_ge1 : 1 ≤ M := by
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    exact le_trans (by linarith) (le_max_left _ _)
  let ε : ℝ := Real.exp (-M)
  have hε_pos : 0 < ε := Real.exp_pos (-M)
  have hε_le_half : ε ≤ 1 / 2 := by
    have h1 : Real.exp (-M) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
    exact le_trans h1 h3
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_ge_half : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
  let ν₀ : Measure (Fin d → ℝ) :=
    ENNReal.ofReal (1 - ε) • Measure.dirac p₀ + ENNReal.ofReal ε • Measure.dirac p₁
  haveI hν₀_prob : IsProbabilityMeasure ν₀ := by
    constructor
    simp only [ν₀, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (le_of_lt h1mε_pos) (le_of_lt hε_pos)]
    norm_num
  let ν : Fin N → Measure (Fin d → ℝ) := fun _ => ν₀
  let π : Measure (Fin N → Fin d → ℝ) := Measure.pi ν
  let e : Fin N → Fin N → Fin d → ℝ := fun k j => if j = k then p₁ else p₀
  have he_inj : Function.Injective e := by
    intro k₁ k₂ h
    by_contra hne
    have := congrFun h k₁
    simp [e, hne] at this
    exact hp_ne this.symm
  have hν₀_p0 : ν₀ {p₀} = ENNReal.ofReal (1 - ε) := by
    simp [ν₀, Measure.dirac_apply' _ (measurableSet_singleton p₀), hp_ne]
  have hν₀_p1 : ν₀ {p₁} = ENNReal.ofReal ε := by
    simp [ν₀, Measure.dirac_apply' _ (measurableSet_singleton p₁), hp_ne.symm]
  have hπ_e : ∀ k : Fin N, π {e k} = ENNReal.ofReal (ε * (1 - ε) ^ (N - 1)) := by
    intro k
    rw [pi_singleton_eval]
    have hprod : (∏ i : Fin N, ν₀ {e k i}) =
        ν₀ {p₁} * ∏ i ∈ Finset.univ.erase k, ν₀ {p₀} := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      · simp [e]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [e, (Finset.mem_erase.mp hi).1]
    rw [hprod, hν₀_p1, hν₀_p0, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (le_of_lt h1mε_pos),
      ← ENNReal.ofReal_mul (le_of_lt hε_pos)]
  let q : ℝ := ε * (1 - ε) ^ (N - 1)
  have hq_pos : 0 < q := mul_pos hε_pos (pow_pos h1mε_pos _)
  let dens : ℝ := ((N : ℝ) * q)⁻¹
  have hdens_pos : 0 < dens := inv_pos.mpr (mul_pos hN_rpos hq_pos)
  let f : (Fin N → Fin d → ℝ) → ℝ≥0∞ :=
    fun x => if ∃ k : Fin N, x = e k then ENNReal.ofReal dens else 0
  have hf_meas : Measurable f := by
    have hset : MeasurableSet (⋃ k : Fin N, ({e k} : Set (Fin N → Fin d → ℝ))) :=
      MeasurableSet.iUnion fun k => measurableSet_singleton (e k)
    have hfun : f = Set.indicator (⋃ k : Fin N, {e k}) (fun _ => ENNReal.ofReal dens) := by
      ext x; simp [f, Set.indicator, eq_comm]
    rw [hfun]
    exact measurable_const.indicator hset
  let μ : Measure (Fin N → Fin d → ℝ) := π.withDensity f
  have hμ_eq : μ = ∑ k : Fin N, ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (e k) := by
    have hwd := withDensity_finset_indicator π e he_inj (ENNReal.ofReal dens) f fun x => by
      by_cases hex : ∃ k : Fin N, x = e k
      · rcases hex with ⟨k₀, rfl⟩
        rw [Finset.sum_eq_single k₀]
        · simp [f, Set.indicator]
        · intro k _ hkne; simp [Set.indicator, he_inj.ne hkne.symm]
        · intro hk; exact (hk (Finset.mem_univ k₀)).elim
      · simp only [f, if_neg hex]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : x ≠ e k := fun h => hex ⟨k, h⟩
        simp [Set.indicator, hne]
    rw [show μ = π.withDensity f from rfl, hwd]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hπ_e k, ← ENNReal.ofReal_mul (le_of_lt hdens_pos)]
    congr 2
    dsimp [dens, q]
    field_simp [ne_of_gt hN_rpos, ne_of_gt hq_pos]
  haveI hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ_eq, Measure.finset_sum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      mul_one_div_cancel (ne_of_gt hN_rpos), ENNReal.ofReal_one]
  have hμ_ac : μ ≪ π := withDensity_absolutelyContinuous π f
  let g : (Fin d → ℝ) → ℝ≥0∞ :=
    fun y => if y = p₀ then ENNReal.ofReal (((N : ℝ) - 1) / ((N : ℝ) * (1 - ε)))
      else ENNReal.ofReal (1 / ((N : ℝ) * ε))
  have hg_meas : Measurable g := by
    have hfun : g = fun y => Set.indicator {p₀} (fun _ => ENNReal.ofReal (((N : ℝ) - 1) / ((N : ℝ) * (1 - ε)))) y +
        Set.indicator ({p₀}ᶜ) (fun _ => ENNReal.ofReal (1 / ((N : ℝ) * ε))) y := by
      ext y; by_cases h : y = p₀ <;> simp [g, Set.indicator, h]
    rw [hfun]
    exact (measurable_const.indicator (measurableSet_singleton p₀)).add
      (measurable_const.indicator (measurableSet_singleton p₀).compl)
  have hmarg_eq : ∀ i : Fin N, μ.map (fun x => x i) = ν₀.withDensity g := by
    intro i
    have hmeval : Measurable (fun x : Fin N → Fin d → ℝ => x i) := measurable_pi_apply i
    have hmap_sum : μ.map (fun x => x i) =
        ∑ k : Fin N, (ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (e k)).map (fun x => x i) := by
      ext s hs
      rw [hμ_eq, Measure.map_apply hmeval hs, Measure.finset_sum_apply, Measure.finset_sum_apply]
      refine Finset.sum_congr rfl fun k _ => (Measure.map_apply hmeval hs).symm
    rw [hmap_sum]
    have hsum : (∑ k : Fin N, (ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (e k)).map (fun x => x i)) =
        ENNReal.ofReal (((N : ℝ) - 1) / (N : ℝ)) • Measure.dirac p₀ +
          ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac p₁ := by
      have hdirac_map : ∀ k : Fin N,
          (ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (e k)).map (fun x => x i) =
            ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (e k i) := by
        intro k
        ext s hs
        rw [Measure.map_apply hmeval hs, Measure.smul_apply, Measure.smul_apply,
          Measure.dirac_apply' _ (hmeval hs), Measure.dirac_apply' _ hs]
        rfl
      simp_rw [hdirac_map]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
      congr 1
      · have hrest : ∑ k ∈ Finset.univ.erase i,
            ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac (e k i) =
            ∑ _k ∈ Finset.univ.erase i, ENNReal.ofReal (1 / (N : ℝ)) • Measure.dirac p₀ := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp [e, (Finset.mem_erase.mp hk).1.symm]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
        congr 1
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        ring
      · simp [e]
    rw [hsum]
    have hwd := withDensity_twoPoint (p₀ := p₀) (p₁ := p₁) (ENNReal.ofReal (1 - ε)) (ENNReal.ofReal ε) g hg_meas
    change _ = (ENNReal.ofReal (1 - ε) • Measure.dirac p₀ + ENNReal.ofReal ε • Measure.dirac p₁).withDensity g
    rw [hwd]
    simp only [g, if_pos rfl, if_neg hp_ne.symm]
    congr 1
    · rw [← ENNReal.ofReal_mul (le_of_lt h1mε_pos)]
      congr 2
      field_simp [ne_of_gt h1mε_pos, ne_of_gt hN_rpos]
    · rw [← ENNReal.ofReal_mul (le_of_lt hε_pos)]
      congr 2
      field_simp [ne_of_gt hε_pos, ne_of_gt hN_rpos]
  have hmarg_ac : ∀ i : Fin N, μ.map (fun x => x i) ≪ ν i := by
    intro i
    rw [hmarg_eq i]
    exact withDensity_absolutelyContinuous ν₀ g
  -- Exact joint Rényi divergence:
  have hjoint_eq : renyiDiv a μ π = -Real.log (N : ℝ) - Real.log ε - ((N - 1 : ℕ) : ℝ) * Real.log (1 - ε) := by
    unfold renyiDiv
    have hrn := Measure.rnDeriv_withDensity π hf_meas
    have hint_eq : ∫ x, (μ.rnDeriv π x).toReal ^ a ∂π = ∫ x, (f x).toReal ^ a ∂π :=
      integral_congr_ae (by filter_upwards [hrn] with x hx; rw [hx])
    rw [hint_eq]
    have hfun_eq : (fun x => (f x).toReal ^ a) =
        fun x => ∑ k : Fin N, Set.indicator {e k} (fun _ => dens ^ a) x := by
      ext x
      by_cases hex : ∃ k : Fin N, x = e k
      · rcases hex with ⟨k₀, rfl⟩
        rw [Finset.sum_eq_single k₀]
        · simp [f, Set.indicator, ENNReal.toReal_ofReal (le_of_lt hdens_pos)]
        · intro k _ hkne; simp [Set.indicator, he_inj.ne hkne.symm]
        · intro hk; exact (hk (Finset.mem_univ k₀)).elim
      · have hzero : (f x).toReal ^ a = 0 := by
          simp [f, hex, Real.zero_rpow (ne_of_gt ha0)]
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : x ≠ e k := fun h => hex ⟨k, h⟩
        simp [Set.indicator, hne]
    rw [hfun_eq, integral_finsetSum]
    swap
    · intro k _
      exact (integrable_const (dens ^ a)).indicator (measurableSet_singleton (e k))
    have hterm : ∀ k : Fin N,
        ∫ x, Set.indicator {e k} (fun _ => dens ^ a) x ∂π = q * dens ^ a := by
      intro k
      rw [integral_indicator (measurableSet_singleton (e k)), setIntegral_const,
        Measure.real_def, hπ_e k, ENNReal.toReal_ofReal (le_of_lt hq_pos), smul_eq_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hval : (N : ℝ) * (q * dens ^ a) = ((N : ℝ) * q) ^ (1 - a) := by
      dsimp [dens]
      rw [Real.inv_rpow (le_of_lt (mul_pos hN_rpos hq_pos)), ← mul_assoc, ← div_eq_mul_inv,
        Real.rpow_sub (mul_pos hN_rpos hq_pos), Real.rpow_one]
    rw [hval, Real.log_rpow (mul_pos hN_rpos hq_pos),
      Real.log_mul (ne_of_gt hN_rpos) (ne_of_gt hq_pos),
      Real.log_mul (ne_of_gt hε_pos) (ne_of_gt (pow_pos h1mε_pos (N - 1))),
      Real.log_pow]
    have h1ma_div : (a - 1)⁻¹ * (1 - a) = -1 := by
      have : 1 - a = -(a - 1) := by ring
      rw [this, mul_neg, inv_mul_cancel₀ (ne_of_gt ha1_pos)]
    calc (a - 1)⁻¹ * ((1 - a) * (Real.log (N : ℝ) + (Real.log ε + ((N - 1 : ℕ) : ℝ) * Real.log (1 - ε))))
        = ((a - 1)⁻¹ * (1 - a)) * (Real.log (N : ℝ) + (Real.log ε + ((N - 1 : ℕ) : ℝ) * Real.log (1 - ε))) := by ring
      _ = -Real.log (N : ℝ) - Real.log ε - ((N - 1 : ℕ) : ℝ) * Real.log (1 - ε) := by rw [h1ma_div]; ring
  have hlogε : Real.log ε = -M := Real.log_exp (-M)
  have hjoint_nonneg : 0 ≤ renyiDiv a μ π := by
    rw [hjoint_eq, hlogε]
    have h1 : Real.log (1 - ε) ≤ 0 := Real.log_nonpos (le_of_lt h1mε_pos) (by linarith)
    have h2 : 0 ≤ -(((N - 1 : ℕ) : ℝ) * Real.log (1 - ε)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h1)
    have hM_ge_logN : Real.log (N : ℝ) + 1 ≤ M := le_max_left _ _
    linarith
  have hjoint_le : renyiDiv a μ π ≤ M + (N : ℝ) * Real.log 2 := by
    rw [hjoint_eq, hlogε]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hlog1mε : -Real.log 2 ≤ Real.log (1 - ε) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) h1mε_ge_half
      rwa [one_div, Real.log_inv] at this
    have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hneg_le : -(((N - 1 : ℕ) : ℝ) * Real.log (1 - ε)) ≤ (N : ℝ) * Real.log 2 := by
      calc -(((N - 1 : ℕ) : ℝ) * Real.log (1 - ε))
          = ((N - 1 : ℕ) : ℝ) * (-Real.log (1 - ε)) := by ring
        _ ≤ ((N - 1 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hN1_le (le_of_lt (Real.log_pos (by norm_num)))
    linarith
  -- Lower bound on each marginal Rényi divergence:
  have hmarg_ge : ∀ i : Fin N, M - (a / (a - 1)) * Real.log (N : ℝ) ≤
      renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    intro i
    dsimp [ν]
    rw [hmarg_eq i]
    unfold renyiDiv
    have hrn := Measure.rnDeriv_withDensity ν₀ hg_meas
    have hint_eq : ∫ y, ((ν₀.withDensity g).rnDeriv ν₀ y).toReal ^ a ∂ν₀ =
        ∫ y, (g y).toReal ^ a ∂ν₀ :=
      integral_congr_ae (by filter_upwards [hrn] with y hy; rw [hy])
    rw [hint_eq]
    have hval : ∫ y, (g y).toReal ^ a ∂ν₀ =
        (1 - ε) * (((N : ℝ) - 1) / ((N : ℝ) * (1 - ε))) ^ a +
          ε * (1 / ((N : ℝ) * ε)) ^ a := by
      rw [integral_twoPoint p₀ p₁ (le_of_lt h1mε_pos) (le_of_lt hε_pos)]
      have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        linarith
      dsimp [g]
      rw [if_pos rfl, if_neg hp_ne.symm,
        ENNReal.toReal_ofReal (div_nonneg hN1_nn (mul_nonneg (le_of_lt hN_rpos) (le_of_lt h1mε_pos))),
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) * ε))]
    rw [hval]
    have hterm1_nn : 0 ≤ (1 - ε) * (((N : ℝ) - 1) / ((N : ℝ) * (1 - ε))) ^ a := by
      have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        linarith
      exact mul_nonneg (le_of_lt h1mε_pos) (Real.rpow_nonneg (div_nonneg hN1_nn (by positivity)) a)
    have hterm2_pos : 0 < ε * (1 / ((N : ℝ) * ε)) ^ a := by positivity
    have hge : ε * (1 / ((N : ℝ) * ε)) ^ a ≤
        (1 - ε) * (((N : ℝ) - 1) / ((N : ℝ) * (1 - ε))) ^ a + ε * (1 / ((N : ℝ) * ε)) ^ a := by
      linarith
    have hlog_ge := Real.log_le_log hterm2_pos hge
    have hterm2_log : Real.log (ε * (1 / ((N : ℝ) * ε)) ^ a) =
        (a - 1) * M - a * Real.log (N : ℝ) := by
      rw [Real.log_mul (ne_of_gt hε_pos) (ne_of_gt (Real.rpow_pos_of_pos (by positivity) a)),
        Real.log_rpow (by positivity), one_div, Real.log_inv,
        Real.log_mul (ne_of_gt hN_rpos) (ne_of_gt hε_pos), hlogε]
      ring
    rw [hterm2_log] at hlog_ge
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt (inv_pos.mpr ha1_pos))
    have hsimp : (a - 1)⁻¹ * ((a - 1) * M - a * Real.log (N : ℝ)) =
        M - (a / (a - 1)) * Real.log (N : ℝ) := by
      field_simp [ne_of_gt ha1_pos]
    linarith
  have hmain := hc N hN_pos ν μ (fun _ => hν₀_prob) hμ_prob hμ_ac hmarg_ac
  have hlhs : (N : ℝ) * (M - (a / (a - 1)) * Real.log (N : ℝ)) ≤
      ∑ i : Fin N, renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hmarg_ge i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hrhs : c * renyiDiv a μ π ≤ cpos * (M + (N : ℝ) * Real.log 2) := by
    calc c * renyiDiv a μ π
        ≤ cpos * renyiDiv a μ π := mul_le_mul_of_nonneg_right (le_max_left c 0) hjoint_nonneg
      _ ≤ cpos * (M + (N : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left hjoint_le hcpos_nn
  have hM_big : cpos * (N : ℝ) * Real.log 2 + (N : ℝ) * (a / (a - 1)) * Real.log (N : ℝ) + 2 ≤ M :=
    le_max_right _ _
  have hdiff : ((N : ℝ) - cpos) * M ≥ M := by
    have h1 : 1 ≤ (N : ℝ) - cpos := by linarith
    nlinarith
  nlinarith

private theorem main_proof :
    ∀ (a : ℝ), 0 < a → a ≠ 1 → ∀ (d : ℕ), 0 < d →
      ¬ ∃ c : ℝ, ∀ (n : ℕ), 0 < n →
        ∀ (ν : Fin n → Measure (Fin d → ℝ)) (μ : Measure (Fin n → Fin d → ℝ)),
          (∀ i, IsProbabilityMeasure (ν i)) →
          IsProbabilityMeasure μ →
          μ ≪ Measure.pi ν →
          (∀ i, μ.map (fun x => x i) ≪ ν i) →
          ∑ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) ≤
            c * renyiDiv a μ (Measure.pi ν) := by
  intro a ha0 ha1 d hd ⟨c, hc⟩
  rcases lt_or_gt_of_ne ha1 with hlt | hgt
  · exact case_lt_one a ha0 hlt d hd c hc
  · exact case_gt_one a hgt d hd c hc

end OMA.P_mo_463186

theorem OMA.solution : type_of% @OMA.S_mo_463186.main := OMA.P_mo_463186.main_proof
