import OMAStatements.S_mo_327701

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace OMA.Mo327701Disproof

open OMA.S_mo_327701

/-- Tent spike of height `1` supported on `[0, 2^{-n}]`, peaking at `2^{-(n+1)}`, with `tent n 0 = 0`. -/
private noncomputable def tent (n : ℕ) (t : ℝ≥0) : ℝ :=
  max 0 (1 - |(2 : ℝ) ^ (n + 1) * (t : ℝ) - 1|)

private lemma continuous_tent (n : ℕ) : Continuous (tent n) := by
  unfold tent
  fun_prop

private lemma cadlag_of_continuous {x : ℝ≥0 → ℝ} (hx : Continuous x) : Cadlag x := by
  refine ⟨fun t => hx.continuousAt.continuousWithinAt, fun t _ => ⟨x t, ?_⟩⟩
  exact tendsto_nhdsWithin_of_tendsto_nhds (hx.tendsto t)

private lemma tent_zero (n : ℕ) : tent n 0 = 0 := by
  simp [tent]

private lemma tent_peak (n : ℕ) :
    tent n ⟨(2 : ℝ)⁻¹ ^ (n + 1), by positivity⟩ = 1 := by
  unfold tent
  change max 0 (1 - |(2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) - 1|) = 1
  have hmul : (2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  rw [hmul]
  norm_num

private lemma tent_eq_zero_of_ge {n : ℕ} {t : ℝ≥0} (ht : (2 : ℝ)⁻¹ ^ n ≤ (t : ℝ)) :
    tent n t = 0 := by
  unfold tent
  rw [max_eq_left_iff]
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (t : ℝ) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ n := by
        rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
      _ ≤ (2 : ℝ) ^ (n + 1) * (t : ℝ) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
  have h2 : 1 ≤ |(2 : ℝ) ^ (n + 1) * (t : ℝ) - 1| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  linarith

/-- Running capped supremum `G x u = ⨆ t ≤ u, ofReal (min |x t| 1)`. -/
private noncomputable def runSup (x : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (_ : t ≤ u), ENNReal.ofReal (min |x t| 1)

private lemma runSup_mono (x : ℝ≥0 → ℝ) : Monotone (runSup x) := by
  intro u v huv
  refine iSup₂_le fun t ht => ?_
  exact le_iSup₂_of_le t (le_trans ht huv) le_rfl

private lemma runSup_le_one (x : ℝ≥0 → ℝ) (u : ℝ≥0) : runSup x u ≤ 1 := by
  refine iSup₂_le fun t _ => ?_
  calc
    ENNReal.ofReal (min |x t| 1) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = 1 := ENNReal.ofReal_one

private lemma runSup_zero (u : ℝ≥0) : runSup (fun _ => (0 : ℝ)) u = 0 := by
  simp [runSup]

private lemma runSup_tent {n : ℕ} {u : ℝ≥0} (hu : (1 : ℝ≥0) ≤ u) : runSup (tent n) u = 1 := by
  refine le_antisymm (runSup_le_one _ _) ?_
  let t0 : ℝ≥0 := ⟨(2 : ℝ)⁻¹ ^ (n + 1), by positivity⟩
  have ht0_le : t0 ≤ u := by
    refine le_trans ?_ hu
    change (2 : ℝ)⁻¹ ^ (n + 1) ≤ (1 : ℝ)
    exact pow_le_one₀ (by norm_num) (by norm_num)
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal (min |tent n t0| 1) := by
      rw [tent_peak]; norm_num
    _ ≤ runSup (tent n) u := le_iSup₂_of_le t0 ht0_le le_rfl

/-- Test functional `F y = (∫⁻ u in Ioc 1 2, runSup y u.toNNReal).toReal`. -/
private noncomputable def F (y : {x : ℝ≥0 → ℝ // Cadlag x}) : ℝ :=
  (∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 u.toNNReal).toReal

private lemma lintegral_runSup_le_one (x : ℝ≥0 → ℝ) :
    ∫⁻ u in Ioc (1 : ℝ) 2, runSup x u.toNNReal ≤ 1 := by
  calc
    ∫⁻ u in Ioc (1 : ℝ) 2, runSup x u.toNNReal ≤ ∫⁻ _u in Ioc (1 : ℝ) 2, (1 : ℝ≥0∞) :=
      lintegral_mono fun _ => runSup_le_one x _
    _ = volume (Ioc (1 : ℝ) 2) := by simp
    _ = 1 := by rw [Real.volume_Ioc]; norm_num

private lemma F_bounded (y : {x : ℝ≥0 → ℝ // Cadlag x}) : |F y| ≤ 1 := by
  unfold F
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    (∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 u.toNNReal).toReal ≤ (1 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top (lintegral_runSup_le_one y.1)
    _ = 1 := by simp

private lemma F_zero : F ⟨fun _ => 0, cadlag_of_continuous continuous_const⟩ = 0 := by
  simp [F, runSup_zero]

private lemma F_tent (n : ℕ) : F ⟨tent n, cadlag_of_continuous (continuous_tent n)⟩ = 1 := by
  unfold F
  have hcongr : ∫⁻ u in Ioc (1 : ℝ) 2, runSup (tent n) u.toNNReal =
      ∫⁻ _u in Ioc (1 : ℝ) 2, (1 : ℝ≥0∞) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu1 : (1 : ℝ≥0) ≤ u.toNNReal := by
      change (1 : ℝ) ≤ (u.toNNReal : ℝ)
      rw [Real.coe_toNNReal u (by linarith [hu.1])]
      exact le_of_lt hu.1
    exact runSup_tent hu1
  rw [hcongr]
  simp [Real.volume_Ioc]
  norm_num

/-- Linear scaling change of variables for `setLIntegral` on `Ioc 1 2` (requires no measurability!). -/
private lemma setLIntegral_comp_mul_Ioc {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioc (1 : ℝ) 2, f (c * u) =
      ENNReal.ofReal c⁻¹ * ∫⁻ v in Ioc c (2 * c), f v := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hind : ∀ u : ℝ, (Ioc (1 : ℝ) 2).indicator (fun u => f (c * u)) u =
      ((Ioc c (2 * c)).indicator f) (c * u) := by
    intro u
    by_cases hu : u ∈ Ioc (1 : ℝ) 2
    · have hcu : c * u ∈ Ioc c (2 * c) := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      simp [Set.indicator_of_mem hu, Set.indicator_of_mem hcu]
    · have hcu : c * u ∉ Ioc c (2 * c) := by
        intro hmem
        apply hu
        exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hcu]
  rw [← lintegral_indicator measurableSet_Ioc]
  simp_rw [hind]
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc0).toMeasurableEquiv
  have hmap := lintegral_map_equiv ((Ioc c (2 * c)).indicator f) e (μ := volume)
  have he_apply : (e : ℝ → ℝ) = (c * ·) := rfl
  rw [he_apply] at hmap
  rw [← hmap, Real.map_volume_mul_left hc0, lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hc), lintegral_indicator measurableSet_Ioc]

/-- Key `gam` consequence: if `StrictMono l`, `Surjective l`, and `gam l ≤ ENNReal.ofReal δ`,
then `l 0 = 0` and `e^{-δ} * t ≤ l t ≤ e^δ * t` for all `t : ℝ≥0`. -/
private lemma gam_bounds {l : ℝ≥0 → ℝ≥0} (hmono : StrictMono l) (hsurj : Function.Surjective l)
    {δ : ℝ} (hδ : 0 < δ) (hgam : gam l ≤ ENNReal.ofReal δ) :
    l 0 = 0 ∧ ∀ t : ℝ≥0, Real.exp (-δ) * (t : ℝ) ≤ (l t : ℝ) ∧ (l t : ℝ) ≤ Real.exp δ * (t : ℝ) := by
  have hl0 : l 0 = 0 := by
    obtain ⟨t0, ht0⟩ := hsurj 0
    by_contra hne
    have hpos : 0 < l 0 := pos_iff_ne_zero.mpr hne
    have hle : l 0 ≤ l t0 := hmono.monotone zero_le
    rw [ht0] at hle
    exact not_lt_of_ge hle hpos
  refine ⟨hl0, fun t => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0; simp [hl0]
  · have ht_pos : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht0
    have hlt_pos : (0 : ℝ) < (l t : ℝ) := by
      have : l 0 < l t := hmono ht_pos
      rw [hl0] at this
      exact_mod_cast this
    have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have h1 : ENNReal.ofReal |Real.log (((l t : ℝ) - (l 0 : ℝ)) / ((t : ℝ) - (0 : ℝ)))| ≤
        ENNReal.ofReal δ := by
      calc
        _ ≤ gam l := le_iSup₂_of_le t 0 (le_iSup_of_le ht_pos le_rfl)
        _ ≤ ENNReal.ofReal δ := hgam
    have habs : |Real.log ((l t : ℝ) / (t : ℝ))| ≤ δ := by
      rw [hl0, NNReal.coe_zero, sub_zero, sub_zero] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt hδ)).mp h1
    have hbounds := abs_le.mp habs
    have hratio_pos : 0 < (l t : ℝ) / (t : ℝ) := div_pos hlt_pos ht_rpos
    have hlow : Real.exp (-δ) ≤ (l t : ℝ) / (t : ℝ) := by
      rw [← Real.exp_log hratio_pos]
      exact Real.exp_le_exp.mpr hbounds.1
    have hhigh : (l t : ℝ) / (t : ℝ) ≤ Real.exp δ := by
      rw [← Real.exp_log hratio_pos]
      exact Real.exp_le_exp.mpr hbounds.2
    exact ⟨(le_div_iff₀ ht_rpos).mp hlow, (div_le_iff₀ ht_rpos).mp hhigh⟩

private lemma capped_tri (a b : ℝ) : min |a| 1 ≤ min |a - b| 1 + min |b| 1 := by
  have htri : |a| ≤ |a - b| + |b| := by
    have : a = (a - b) + b := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  by_cases h1 : |a - b| ≤ 1
  · by_cases h2 : |b| ≤ 1
    · rw [min_eq_left h1, min_eq_left h2]
      exact le_trans (min_le_left _ _) htri
    · rw [min_eq_right (le_of_not_ge h2)]
      linarith [min_le_right |a| 1, le_min (abs_nonneg (a - b)) (by norm_num : (0 : ℝ) ≤ 1)]
  · rw [min_eq_right (le_of_not_ge h1)]
    linarith [min_le_right |a| 1, le_min (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1)]

/-- Core continuity estimate for `F`: if `skDist x y < ofReal δ` with `0 < δ < Real.log 2`,
then `|F x - F y| ≤ Real.exp 4 * δ + 2 * (Real.exp δ - 1)`. -/
private lemma abs_F_sub_le {x y : {f : ℝ≥0 → ℝ // Cadlag f}} {δ : ℝ}
    (hδ0 : 0 < δ) (hδlog : δ < Real.log 2)
    (hdist : skDist x.1 y.1 < ENNReal.ofReal δ) :
    |F x - F y| ≤ Real.exp 4 * δ + 2 * (Real.exp δ - 1) := by
  -- Extract a witness time change l
  unfold skDist at hdist
  rw [iInf_lt_iff] at hdist
  obtain ⟨l, hl⟩ := hdist
  rw [iInf_lt_iff] at hl
  obtain ⟨hmono, hl⟩ := hl
  rw [iInf_lt_iff] at hl
  obtain ⟨hsurj, hmax⟩ := hl
  have hgam_le : gam l ≤ ENNReal.ofReal δ := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmax)
  have hint_lt : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-v)) * dU x.1 y.1 l v.toNNReal <
      ENNReal.ofReal δ := lt_of_le_of_lt (le_max_right _ _) hmax
  obtain ⟨_hl0, hl_bounds⟩ := gam_bounds hmono hsurj hδ0 hgam_le
  let c : ℝ := Real.exp δ
  have hc_pos : 0 < c := Real.exp_pos δ
  have hc_ge1 : 1 ≤ c := Real.one_le_exp (le_of_lt hδ0)
  have hc_le2 : c ≤ 2 := by
    have : Real.exp δ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (le_of_lt hδlog)
    rwa [Real.exp_log (by norm_num)] at this
  -- Common bound on ∫⁻ u in Ioc 1 2, dU x y l (c * u).toNNReal
  have hdU_bound : ∫⁻ u in Ioc (1 : ℝ) 2, dU x.1 y.1 l (c * u).toNNReal ≤
      ENNReal.ofReal (Real.exp 4 * δ) := by
    rw [setLIntegral_comp_mul_Ioc hc_pos (fun v => dU x.1 y.1 l v.toNNReal)]
    have hinv_le1 : ENNReal.ofReal c⁻¹ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hc_ge1)
    have hsub : Ioc c (2 * c) ⊆ Ioi (0 : ℝ) := fun v hv => lt_trans hc_pos hv.1
    have hpt : ∀ v ∈ Ioc c (2 * c),
        dU x.1 y.1 l v.toNNReal ≤
          ENNReal.ofReal (Real.exp 4) * (ENNReal.ofReal (Real.exp (-v)) * dU x.1 y.1 l v.toNNReal) := by
      intro v hv
      have hv4 : v ≤ 4 := by linarith [hv.2]
      have h1 : (1 : ℝ) ≤ Real.exp 4 * Real.exp (-v) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 4) * ENNReal.ofReal (Real.exp (-v)) := by
        rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 4)), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1
      calc
        dU x.1 y.1 l v.toNNReal = 1 * dU x.1 y.1 l v.toNNReal := (one_mul _).symm
        _ ≤ (ENNReal.ofReal (Real.exp 4) * ENNReal.ofReal (Real.exp (-v))) * dU x.1 y.1 l v.toNNReal :=
          mul_le_mul' h2 le_rfl
        _ = ENNReal.ofReal (Real.exp 4) * (ENNReal.ofReal (Real.exp (-v)) * dU x.1 y.1 l v.toNNReal) :=
          mul_assoc _ _ _
    calc
      ENNReal.ofReal c⁻¹ * ∫⁻ v in Ioc c (2 * c), dU x.1 y.1 l v.toNNReal
          ≤ 1 * ∫⁻ v in Ioc c (2 * c), dU x.1 y.1 l v.toNNReal := mul_le_mul' hinv_le1 le_rfl
      _ = ∫⁻ v in Ioc c (2 * c), dU x.1 y.1 l v.toNNReal := one_mul _
      _ ≤ ∫⁻ v in Ioc c (2 * c),
            ENNReal.ofReal (Real.exp 4) * (ENNReal.ofReal (Real.exp (-v)) * dU x.1 y.1 l v.toNNReal) :=
        setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (Real.exp 4) *
            ∫⁻ v in Ioc c (2 * c), ENNReal.ofReal (Real.exp (-v)) * dU x.1 y.1 l v.toNNReal :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp 4) *
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-v)) * dU x.1 y.1 l v.toNNReal :=
        mul_le_mul' le_rfl (lintegral_mono_set hsub)
      _ ≤ ENNReal.ofReal (Real.exp 4) * ENNReal.ofReal δ :=
        mul_le_mul' le_rfl (le_of_lt hint_lt)
      _ = ENNReal.ofReal (Real.exp 4 * δ) :=
        (ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 4))).symm
  -- Common bound on ∫⁻ u in Ioc 1 2, runSup z (c * u).toNNReal
  have hshift_bound : ∀ z : ℝ≥0 → ℝ,
      ∫⁻ u in Ioc (1 : ℝ) 2, runSup z (c * u).toNNReal ≤
        (∫⁻ v in Ioc (1 : ℝ) 2, runSup z v.toNNReal) + ENNReal.ofReal (2 * (c - 1)) := by
    intro z
    rw [setLIntegral_comp_mul_Ioc hc_pos (fun v => runSup z v.toNNReal)]
    have hinv_le1 : ENNReal.ofReal c⁻¹ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hc_ge1)
    have hsub : Ioc c (2 * c) ⊆ Ioc (1 : ℝ) 2 ∪ Ioc (2 : ℝ) (2 * c) := by
      intro v hv
      by_cases hv2 : v ≤ 2
      · exact Or.inl ⟨lt_of_le_of_lt hc_ge1 hv.1, hv2⟩
      · exact Or.inr ⟨lt_of_not_ge hv2, hv.2⟩
    have htail : ∫⁻ v in Ioc (2 : ℝ) (2 * c), runSup z v.toNNReal ≤ ENNReal.ofReal (2 * (c - 1)) := by
      calc
        ∫⁻ v in Ioc (2 : ℝ) (2 * c), runSup z v.toNNReal
            ≤ ∫⁻ _v in Ioc (2 : ℝ) (2 * c), (1 : ℝ≥0∞) :=
          lintegral_mono fun _ => runSup_le_one z _
        _ = volume (Ioc (2 : ℝ) (2 * c)) := by simp
        _ = ENNReal.ofReal (2 * c - 2) := Real.volume_Ioc
        _ = ENNReal.ofReal (2 * (c - 1)) := by ring_nf
    calc
      ENNReal.ofReal c⁻¹ * ∫⁻ v in Ioc c (2 * c), runSup z v.toNNReal
          ≤ 1 * ∫⁻ v in Ioc c (2 * c), runSup z v.toNNReal := mul_le_mul' hinv_le1 le_rfl
      _ = ∫⁻ v in Ioc c (2 * c), runSup z v.toNNReal := one_mul _
      _ ≤ ∫⁻ v in Ioc (1 : ℝ) 2 ∪ Ioc (2 : ℝ) (2 * c), runSup z v.toNNReal :=
        lintegral_mono_set hsub
      _ ≤ (∫⁻ v in Ioc (1 : ℝ) 2, runSup z v.toNNReal) +
            ∫⁻ v in Ioc (2 : ℝ) (2 * c), runSup z v.toNNReal :=
        lintegral_union_le _ _ _
      _ ≤ (∫⁻ v in Ioc (1 : ℝ) 2, runSup z v.toNNReal) + ENNReal.ofReal (2 * (c - 1)) :=
        add_le_add le_rfl htail
  have hmeas_shift : ∀ z : ℝ≥0 → ℝ, Measurable (fun u : ℝ => runSup z (c * u).toNNReal) := by
    intro z
    have hmono_z : Monotone (fun u : ℝ => runSup z (c * u).toNNReal) := fun a b hab =>
      runSup_mono z (Real.toNNReal_mono (mul_le_mul_of_nonneg_left hab (le_of_lt hc_pos)))
    exact hmono_z.measurable
  -- Pointwise comparison 1: runSup x u ≤ dU x y l (c * u) + runSup y (c * u)
  have hpt1 : ∀ u ∈ Ioc (1 : ℝ) 2,
      runSup x.1 u.toNNReal ≤ dU x.1 y.1 l (c * u).toNNReal + runSup y.1 (c * u).toNNReal := by
    intro u hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu.1
    refine iSup₂_le fun t ht => ?_
    have htu : (t : ℝ) ≤ u := by
      have : (t : ℝ) ≤ (u.toNNReal : ℝ) := by exact_mod_cast ht
      rwa [Real.coe_toNNReal u (le_of_lt hu_pos)] at this
    have ht_le_cu : t ≤ (c * u).toNNReal := by
      change (t : ℝ) ≤ ((c * u).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (by positivity)]
      nlinarith
    have hlt_le_cu : l t ≤ (c * u).toNNReal := by
      change (l t : ℝ) ≤ ((c * u).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (by positivity)]
      have := (hl_bounds t).2
      nlinarith
    calc
      ENNReal.ofReal (min |x.1 t| 1)
          ≤ ENNReal.ofReal (min |x.1 t - y.1 (l t)| 1 + min |y.1 (l t)| 1) :=
        ENNReal.ofReal_le_ofReal (capped_tri (x.1 t) (y.1 (l t)))
      _ = ENNReal.ofReal (min |x.1 t - y.1 (l t)| 1) + ENNReal.ofReal (min |y.1 (l t)| 1) :=
        ENNReal.ofReal_add (le_min (abs_nonneg _) (by norm_num)) (le_min (abs_nonneg _) (by norm_num))
      _ ≤ dU x.1 y.1 l (c * u).toNNReal + runSup y.1 (c * u).toNNReal := by
        refine add_le_add ?_ (le_iSup₂_of_le (l t) hlt_le_cu le_rfl)
        have h1 : min t (c * u).toNNReal = t := min_eq_left ht_le_cu
        have h2 : min (l t) (c * u).toNNReal = l t := min_eq_left hlt_le_cu
        calc
          ENNReal.ofReal (min |x.1 t - y.1 (l t)| 1)
              = ENNReal.ofReal (min (dist (x.1 (min t (c * u).toNNReal))
                  (y.1 (min (l t) (c * u).toNNReal))) 1) := by
                rw [h1, h2, Real.dist_eq]
          _ ≤ dU x.1 y.1 l (c * u).toNNReal := le_iSup (fun t' : ℝ≥0 =>
                ENNReal.ofReal (min (dist (x.1 (min t' (c * u).toNNReal))
                  (y.1 (min (l t') (c * u).toNNReal))) 1)) t
  -- Pointwise comparison 2: runSup y u ≤ dU x y l (c * u) + runSup x (c * u)
  have hpt2 : ∀ u ∈ Ioc (1 : ℝ) 2,
      runSup y.1 u.toNNReal ≤ dU x.1 y.1 l (c * u).toNNReal + runSup x.1 (c * u).toNNReal := by
    intro u hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu.1
    refine iSup₂_le fun s hs => ?_
    obtain ⟨t, hlt_eq⟩ := hsurj s
    have hsu : (s : ℝ) ≤ u := by
      have : (s : ℝ) ≤ (u.toNNReal : ℝ) := by exact_mod_cast hs
      rwa [Real.coe_toNNReal u (le_of_lt hu_pos)] at this
    have ht_le_cu : t ≤ (c * u).toNNReal := by
      change (t : ℝ) ≤ ((c * u).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (by positivity)]
      have hlow := (hl_bounds t).1
      rw [hlt_eq] at hlow
      have hmul : Real.exp δ * (Real.exp (-δ) * (t : ℝ)) ≤ Real.exp δ * (s : ℝ) :=
        mul_le_mul_of_nonneg_left hlow (le_of_lt (Real.exp_pos δ))
      have hcancel : Real.exp δ * (Real.exp (-δ) * (t : ℝ)) = (t : ℝ) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hcancel] at hmul
      nlinarith
    have hlt_le_cu : l t ≤ (c * u).toNNReal := by
      rw [hlt_eq]
      change (s : ℝ) ≤ ((c * u).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (by positivity)]
      nlinarith
    calc
      ENNReal.ofReal (min |y.1 s| 1)
          ≤ ENNReal.ofReal (min |y.1 s - x.1 t| 1 + min |x.1 t| 1) :=
        ENNReal.ofReal_le_ofReal (capped_tri (y.1 s) (x.1 t))
      _ = ENNReal.ofReal (min |x.1 t - y.1 (l t)| 1) + ENNReal.ofReal (min |x.1 t| 1) := by
        rw [hlt_eq, abs_sub_comm]
        exact ENNReal.ofReal_add (le_min (abs_nonneg _) (by norm_num)) (le_min (abs_nonneg _) (by norm_num))
      _ ≤ dU x.1 y.1 l (c * u).toNNReal + runSup x.1 (c * u).toNNReal := by
        refine add_le_add ?_ (le_iSup₂_of_le t ht_le_cu le_rfl)
        have h1 : min t (c * u).toNNReal = t := min_eq_left ht_le_cu
        have h2 : min (l t) (c * u).toNNReal = l t := min_eq_left hlt_le_cu
        calc
          ENNReal.ofReal (min |x.1 t - y.1 (l t)| 1)
              = ENNReal.ofReal (min (dist (x.1 (min t (c * u).toNNReal))
                  (y.1 (min (l t) (c * u).toNNReal))) 1) := by
                rw [h1, h2, Real.dist_eq]
          _ ≤ dU x.1 y.1 l (c * u).toNNReal := le_iSup (fun t' : ℝ≥0 =>
                ENNReal.ofReal (min (dist (x.1 (min t' (c * u).toNNReal))
                  (y.1 (min (l t') (c * u).toNNReal))) 1)) t
  -- Integrate both inequalities
  have hint1 : ∫⁻ u in Ioc (1 : ℝ) 2, runSup x.1 u.toNNReal ≤
      (∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 u.toNNReal) +
        ENNReal.ofReal (Real.exp 4 * δ + 2 * (c - 1)) := by
    calc
      ∫⁻ u in Ioc (1 : ℝ) 2, runSup x.1 u.toNNReal
          ≤ ∫⁻ u in Ioc (1 : ℝ) 2, (dU x.1 y.1 l (c * u).toNNReal + runSup y.1 (c * u).toNNReal) :=
        setLIntegral_mono' measurableSet_Ioc hpt1
      _ = (∫⁻ u in Ioc (1 : ℝ) 2, dU x.1 y.1 l (c * u).toNNReal) +
            ∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 (c * u).toNNReal :=
        lintegral_add_right _ (hmeas_shift y.1)
      _ ≤ ENNReal.ofReal (Real.exp 4 * δ) +
            ((∫⁻ v in Ioc (1 : ℝ) 2, runSup y.1 v.toNNReal) + ENNReal.ofReal (2 * (c - 1))) :=
        add_le_add hdU_bound (hshift_bound y.1)
      _ = (∫⁻ v in Ioc (1 : ℝ) 2, runSup y.1 v.toNNReal) +
            (ENNReal.ofReal (Real.exp 4 * δ) + ENNReal.ofReal (2 * (c - 1))) := by
        ac_rfl
      _ = (∫⁻ v in Ioc (1 : ℝ) 2, runSup y.1 v.toNNReal) +
            ENNReal.ofReal (Real.exp 4 * δ + 2 * (c - 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
  have hint2 : ∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 u.toNNReal ≤
      (∫⁻ u in Ioc (1 : ℝ) 2, runSup x.1 u.toNNReal) +
        ENNReal.ofReal (Real.exp 4 * δ + 2 * (c - 1)) := by
    calc
      ∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 u.toNNReal
          ≤ ∫⁻ u in Ioc (1 : ℝ) 2, (dU x.1 y.1 l (c * u).toNNReal + runSup x.1 (c * u).toNNReal) :=
        setLIntegral_mono' measurableSet_Ioc hpt2
      _ = (∫⁻ u in Ioc (1 : ℝ) 2, dU x.1 y.1 l (c * u).toNNReal) +
            ∫⁻ u in Ioc (1 : ℝ) 2, runSup x.1 (c * u).toNNReal :=
        lintegral_add_right _ (hmeas_shift x.1)
      _ ≤ ENNReal.ofReal (Real.exp 4 * δ) +
            ((∫⁻ v in Ioc (1 : ℝ) 2, runSup x.1 v.toNNReal) + ENNReal.ofReal (2 * (c - 1))) :=
        add_le_add hdU_bound (hshift_bound x.1)
      _ = (∫⁻ v in Ioc (1 : ℝ) 2, runSup x.1 v.toNNReal) +
            (ENNReal.ofReal (Real.exp 4 * δ) + ENNReal.ofReal (2 * (c - 1))) := by
        ac_rfl
      _ = (∫⁻ v in Ioc (1 : ℝ) 2, runSup x.1 v.toNNReal) +
            ENNReal.ofReal (Real.exp 4 * δ + 2 * (c - 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
  have hfin_x : ∫⁻ u in Ioc (1 : ℝ) 2, runSup x.1 u.toNNReal ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_runSup_le_one x.1)
  have hfin_y : ∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 u.toNNReal ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_runSup_le_one y.1)
  have herr_nn : 0 ≤ Real.exp 4 * δ + 2 * (c - 1) := by
    have : 0 ≤ Real.exp 4 * δ := by positivity
    linarith
  have hFx_le : F x ≤ F y + (Real.exp 4 * δ + 2 * (c - 1)) := by
    unfold F
    calc
      (∫⁻ u in Ioc (1 : ℝ) 2, runSup x.1 u.toNNReal).toReal
          ≤ ((∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 u.toNNReal) +
              ENNReal.ofReal (Real.exp 4 * δ + 2 * (c - 1))).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_y, ENNReal.ofReal_ne_top⟩) hint1
      _ = (∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 u.toNNReal).toReal +
            (Real.exp 4 * δ + 2 * (c - 1)) := by
        rw [ENNReal.toReal_add hfin_y ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal herr_nn]
  have hFy_le : F y ≤ F x + (Real.exp 4 * δ + 2 * (c - 1)) := by
    unfold F
    calc
      (∫⁻ u in Ioc (1 : ℝ) 2, runSup y.1 u.toNNReal).toReal
          ≤ ((∫⁻ u in Ioc (1 : ℝ) 2, runSup x.1 u.toNNReal) +
              ENNReal.ofReal (Real.exp 4 * δ + 2 * (c - 1))).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_x, ENNReal.ofReal_ne_top⟩) hint2
      _ = (∫⁻ u in Ioc (1 : ℝ) 2, runSup x.1 u.toNNReal).toReal +
            (Real.exp 4 * δ + 2 * (c - 1)) := by
        rw [ENNReal.toReal_add hfin_x ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal herr_nn]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma continuous_F : @Continuous _ _ (skorokhodTopology ℝ) _ F := by
  letI : TopologicalSpace {x : ℝ≥0 → ℝ // Cadlag x} := skorokhodTopology ℝ
  rw [continuous_def]
  intro U hU x hx
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU (F x) hx
  -- Choose δ ∈ (0, log 2) with exp 4 * δ + 2 * (exp δ - 1) < ε
  have htend : Tendsto (fun δ : ℝ => Real.exp 4 * δ + 2 * (Real.exp δ - 1)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ => Real.exp 4 * δ + 2 * (Real.exp δ - 1)) := by fun_prop
    simpa using hcont.tendsto 0
  have hev := htend.eventually (gt_mem_nhds hε)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  let δ : ℝ := min (r / 2) (Real.log 2 / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hlog2)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hδ_lt_log2 : δ < Real.log 2 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hlog2)
  have hδ_err : Real.exp 4 * δ + 2 * (Real.exp δ - 1) < ε := by
    apply hr
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact hδ_lt_r
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ_pos, fun y hy => ?_⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (abs_F_sub_le hδ_pos hδ_lt_log2 hy) hδ_err

end OMA.Mo327701Disproof

open OMA.S_mo_327701 OMA.Mo327701Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327701.main) := by
  intro hmain
  let P : Measure Unit := Measure.dirac ()
  let Xn : ℕ → Unit → {x : ℝ≥0 → ℝ // Cadlag x} :=
    fun n _ => ⟨tent n, cadlag_of_continuous (continuous_tent n)⟩
  let X : Unit → {x : ℝ≥0 → ℝ // Cadlag x} :=
    fun _ => ⟨fun _ => 0, cadlag_of_continuous continuous_const⟩
  have hFDD : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      ∀ φ : BoundedContinuousFunction (Fin (k + 1) → ℝ) ℝ,
        Tendsto (fun n => ∫ ω, φ (fun i => (Xn n ω).1 (t i)) ∂P) atTop
          (𝓝 (∫ ω, φ (fun i => (X ω).1 (t i)) ∂P)) := by
    intro k t ht0 hstrict φ
    -- Show that eventually (fun i => tent n (t i)) = (fun _ => 0)
    have hev : ∀ᶠ n in atTop, (fun i => tent n (t i)) = (fun _ => (0 : ℝ)) := by
      by_cases hk : k = 0
      · subst hk
        refine Eventually.of_forall fun n => ?_
        funext i
        have hi0 : i = 0 := Fin.eq_zero i
        rw [hi0, ht0, tent_zero]
      · have hpos1 : (0 : ℝ≥0) < t ⟨1, by omega⟩ := by
          rw [← ht0]
          exact hstrict (by change (0 : ℕ) < 1; omega)
        have hpos1_r : (0 : ℝ) < (t ⟨1, by omega⟩ : ℝ) := by exact_mod_cast hpos1
        have hpow : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        filter_upwards [hpow.eventually (gt_mem_nhds hpos1_r)] with n hn
        funext i
        by_cases hi : i = 0
        · rw [hi, ht0, tent_zero]
        · have hge1 : (⟨1, by omega⟩ : Fin (k + 1)) ≤ i := by
            change 1 ≤ (i : ℕ)
            have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
            omega
          have hti_ge : (t ⟨1, by omega⟩ : ℝ) ≤ (t i : ℝ) := by
            exact_mod_cast hstrict.monotone hge1
          exact tent_eq_zero_of_ge (le_trans (le_of_lt hn) hti_ge)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp only [P, integral_dirac, Xn, X, hn]
  have htend := hmain Unit ℝ P Xn X
    (fun _ _ => measurable_const) (fun _ => measurable_const) (fun _ => continuous_const)
    hFDD F ⟨1, F_bounded⟩ continuous_F
  have hlim : ∫ ω, F (X ω) ∂P = 0 := by simp [P, X, F_zero]
  rw [hlim] at htend
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    refine htend.congr fun n => ?_
    simp only [P, integral_dirac, Xn, F_tent]
  have h0 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at h0
