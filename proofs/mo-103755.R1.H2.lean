import OMAReductions.R_mo_103755_R1
import Mathlib

/-!
# Stopped Itô identity for squared canonical Brownian motion

Proves `OMA.R_mo_103755_R1.H2`: for any canonical Wiener measure `W : Measure Paths`, the pushforward
`W.map squarePath` solves the localized space-time martingale problem `solves (W.map squarePath) 0 squareCoef`.

Setting `G (u, b) = F (u, b ^ 2)`, the chain rule gives `∂_u G + (1/2) ∂_{bb} G = generator squareCoef F u (b^2)`.
On a uniform grid `t_k = s + k * h` of `[s, T]`, we localize to `E_k = A' ∩ {t_k < τ}`, apply 1D Taylor
expansion with integral remainder on small increments `|Δ_k| ≤ δ`, use independent Brownian increments
(`IsPreBrownianReal.indepFun_shift`), Gaussian symmetry and second/fourth moments to bound each step's
error by `2 ε h + C_δ h^2`, telescope the grid sum, and pass to `N → ∞` by dominated convergence.
-/

namespace MO103755H2Proof

open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_103755
open scoped ENNReal NNReal Topology Interval

noncomputable section

-- ### 1. Basic properties of `squarePath`, `halt`, and `past`

private lemma continuous_squarePath : Continuous squarePath := by
  change Continuous (fun w : Paths => w * w)
  exact continuous_id.mul continuous_id

private lemma measurable_squarePath : Measurable squarePath :=
  continuous_squarePath.measurable

private lemma past_le_borel (s : ℝ≥0) : past s ≤ pathMeasurable := by
  apply iSup_le
  intro t
  rw [← measurable_iff_comap_le]
  exact (continuous_eval_const t.val).measurable

private lemma past_mono {s t : ℝ≥0} (h : s ≤ t) : past s ≤ past t := by
  apply iSup_le
  intro u
  exact le_iSup_of_le ⟨u.val, u.property.trans h⟩ le_rfl

private lemma measurable_eval_past {s u : ℝ≥0} (hu : u ≤ s) :
    @Measurable Paths ℝ (past s) inferInstance (fun w => w u) := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le ⟨u, hu⟩ le_rfl

private lemma measurable_squarePath_past (s : ℝ≥0) :
    @Measurable Paths Paths (past s) (past s) squarePath := by
  rw [measurable_iff_comap_le]
  unfold past
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  have heq : (fun w : Paths => (squarePath w) t.val) = fun w => w t.val * w t.val := rfl
  change MeasurableSpace.comap (fun w : Paths => (squarePath w) t.val) inferInstance ≤ _
  rw [heq, ← measurable_iff_comap_le]
  have hm := measurable_eval_past t.property
  exact hm.mul hm

private lemma halt_le (T : ℝ≥0) (R : ℝ) (y : Paths) : halt T R y ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inl rfl)

private lemma lt_halt_iff {T t : ℝ≥0} {R : ℝ} {y : Paths} (ht : t < T) :
    t < halt T R y ↔ ∀ u ≤ t, y u < R := by
  constructor
  · intro hlt u hu
    by_contra hge
    push Not at hge
    have hmem : u ∈ {s : ℝ≥0 | s = T ∨ s ≤ T ∧ R ≤ y s} :=
      Or.inr ⟨hu.trans ht.le, hge⟩
    have hle : halt T R y ≤ u := csInf_le (OrderBot.bddBelow _) hmem
    exact not_lt_of_ge (hle.trans hu) hlt
  · intro hall
    have hcont : Continuous y := y.continuous
    have hlt_t : y t < R := hall t le_rfl
    have hev : ∀ᶠ u in 𝓝 t, y u < R := hcont.continuousAt.eventually (gt_mem_nhds hlt_t)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let t' : ℝ≥0 := min T (t + ⟨δ / 2, by linarith⟩)
    have ht_lt : t < t' := by
      apply lt_min ht
      have hpos : (0 : ℝ≥0) < ⟨δ / 2, by linarith⟩ := by exact_mod_cast half_pos hδ_pos
      exact lt_add_of_pos_right t hpos
    have hle_halt : t' ≤ halt T R y := by
      apply le_csInf ⟨T, Or.inl rfl⟩
      rintro u (rfl | ⟨_, hyu⟩)
      · exact min_le_left _ _
      · by_contra hult
        push Not at hult
        by_cases hut : u ≤ t
        · exact not_lt_of_ge hyu (hall u hut)
        · push Not at hut
          have hdist : dist u t < δ := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hut.le))]
            have h1 : (u : ℝ) < (t : ℝ) + δ / 2 := by
              have : u < t + ⟨δ / 2, by linarith⟩ := lt_of_lt_of_le hult (min_le_right _ _)
              exact_mod_cast this
            linarith
          exact not_lt_of_ge hyu (hδ hdist)
    exact lt_of_lt_of_le ht_lt hle_halt

private lemma halt_min_eq {T s : ℝ≥0} {R : ℝ} {y : Paths} (hs : s ≤ T) :
    halt s R y = min s (halt T R y) := by
  apply le_antisymm
  · apply le_min (halt_le s R y)
    apply le_csInf ⟨T, Or.inl rfl⟩
    rintro u (rfl | ⟨huT, hyu⟩)
    · exact (halt_le s R y).trans hs
    · by_cases hus : u ≤ s
      · exact csInf_le (OrderBot.bddBelow _) (Or.inr ⟨hus, hyu⟩)
      · push Not at hus
        exact (halt_le s R y).trans hus.le
  · apply le_csInf ⟨s, Or.inl rfl⟩
    rintro u (rfl | ⟨hus, hyu⟩)
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (csInf_le (OrderBot.bddBelow _) (Or.inr ⟨hus.trans hs, hyu⟩))

private lemma le_R_of_le_halt {T : ℝ≥0} {R : ℝ} {y : Paths} (h0 : y 0 < R)
    {u : ℝ≥0} (hu : u ≤ halt T R y) : y u ≤ R := by
  by_cases hlt : u < halt T R y
  · by_contra hgt
    push Not at hgt
    have hmem : u ∈ {s : ℝ≥0 | s = T ∨ s ≤ T ∧ R ≤ y s} :=
      Or.inr ⟨hu.trans (halt_le T R y), hgt.le⟩
    exact not_le_of_gt hlt (csInf_le (OrderBot.bddBelow _) hmem)
  · have heq : u = halt T R y := le_antisymm hu (le_of_not_gt hlt)
    subst heq
    by_cases htau0 : halt T R y = 0
    · rw [htau0]; exact h0.le
    · have hpos : (0 : ℝ≥0) < halt T R y := pos_iff_ne_zero.mpr htau0
      have hlim : Tendsto (fun n : ℕ => halt T R y - min (halt T R y) (1 / ((n : ℝ≥0) + 1)))
          atTop (𝓝 (halt T R y)) := by
        have hzero : Tendsto (fun n : ℕ => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
          rw [← NNReal.tendsto_coe]
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hmin0 : Tendsto (fun n : ℕ => min (halt T R y) (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 0) := by
          simpa [min_eq_right zero_le] using tendsto_const_nhds.min hzero
        simpa using tendsto_const_nhds.sub hmin0
      have hy_lim := y.continuous.continuousAt.tendsto.comp hlim
      refine le_of_tendsto hy_lim (Eventually.of_forall fun n => ?_)
      have hsub_lt : halt T R y - min (halt T R y) (1 / ((n : ℝ≥0) + 1)) < halt T R y := by
        apply tsub_lt_self hpos
        exact lt_min hpos (by positivity)
      by_contra hgt
      push Not at hgt
      have hmem : halt T R y - min (halt T R y) (1 / ((n : ℝ≥0) + 1)) ∈
          {s : ℝ≥0 | s = T ∨ s ≤ T ∧ R ≤ y s} :=
        Or.inr ⟨hsub_lt.le.trans (halt_le T R y), hgt.le⟩
      exact not_le_of_gt hsub_lt (csInf_le (OrderBot.bddBelow _) hmem)

private lemma measurableSet_lt_halt_past (T t : ℝ≥0) (R : ℝ) :
    @MeasurableSet Paths (past t) {y : Paths | t < halt T R y} := by
  by_cases ht : t < T
  · obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Iic t)
    have heq : {y : Paths | t < halt T R y} =
        ⋃ n : ℕ, ⋂ u ∈ D, {y : Paths | y u.val ≤ R - 1 / ((n : ℝ) + 1)} := by
      ext y
      simp only [mem_ofPred_eq, lt_halt_iff ht, mem_iUnion, mem_iInter]
      constructor
      · intro hall
        have hcomp : IsCompact (y '' Iic t) :=
          (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).of_isClosed_subset isClosed_Iic
            (fun u hu => ⟨zero_le, hu⟩) |>.image y.continuous
        have hne : (y '' Iic t).Nonempty := ⟨y t, t, Set.mem_Iic.mpr le_rfl, rfl⟩
        obtain ⟨x, ⟨u₀, hu₀, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
        have hpos : 0 < R - y u₀ := sub_pos.mpr (hall u₀ hu₀)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        refine ⟨n, fun u _ => ?_⟩
        have hle : y u.val ≤ y u₀ := hmax ⟨u.val, u.property, rfl⟩
        linarith
      · rintro ⟨n, hn⟩ u hu
        have hcont : Continuous (fun v : Iic t => y v.val) :=
          y.continuous.comp continuous_subtype_val
        have hclosed : IsClosed {v : Iic t | y v.val ≤ R - 1 / ((n : ℝ) + 1)} :=
          isClosed_le hcont continuous_const
        have hsub : D ⊆ {v : Iic t | y v.val ≤ R - 1 / ((n : ℝ) + 1)} := fun v hv => hn v hv
        have hcl : closure D ⊆ {v : Iic t | y v.val ≤ R - 1 / ((n : ℝ) + 1)} :=
          closure_minimal hsub hclosed
        have hmem : (⟨u, hu⟩ : Iic t) ∈ {v : Iic t | y v.val ≤ R - 1 / ((n : ℝ) + 1)} :=
          hcl (by rw [hD_dense.closure_eq]; trivial)
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [show y u ≤ R - 1 / ((n : ℝ) + 1) from hmem]
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      MeasurableSet.biInter hD_cnt fun u _ =>
        measurableSet_le (measurable_eval_past u.property) measurable_const
  · have hempty : {y : Paths | t < halt T R y} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (halt_le T R y).trans (le_of_not_gt ht)
    rw [hempty]
    exact @MeasurableSet.empty Paths (past t)

private lemma measurable_halt (T : ℝ≥0) (R : ℝ) : Measurable (halt T R) := by
  apply measurable_of_Ioi
  intro t
  exact past_le_borel t _ (measurableSet_lt_halt_past T t R)

-- ### 2. Gaussian moments for `gaussianReal 0 v`

private lemma integrable_pow_four_gaussianReal_std :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (1 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  have h2 : Integrable (fun x : ℝ => Real.exp ((-1) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-1)
  refine ((h1.add h2).const_mul 24).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbound : ∀ u : ℝ, 0 ≤ u → u ^ 4 ≤ 24 * Real.exp u := by
    intro u hu
    have hsum := Real.sum_le_exp_of_nonneg hu 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith [pow_nonneg hu 0, pow_nonneg hu 1, pow_nonneg hu 2, pow_nonneg hu 3]
  rcases le_or_gt 0 x with hx | hx
  · have h3 := hbound x hx
    have hpos : 0 < Real.exp ((-1) * x) := Real.exp_pos _
    simp only [Pi.add_apply, one_mul]
    linarith
  · have h3 := hbound (-x) (by linarith)
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [h4] at h3
    simp only [Pi.add_apply, neg_mul, one_mul]
    linarith

private def C4 : ℝ := ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1

private lemma C4_nonneg : 0 ≤ C4 :=
  integral_nonneg fun x => by positivity

private lemma integrable_pow_four_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp [Real.sq_sqrt v.coe_nonneg]
  rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun x : ℝ => (Real.sqrt (v : ℝ) * x) ^ 4) (gaussianReal 0 1)
  have heq : (fun x : ℝ => (Real.sqrt (v : ℝ) * x) ^ 4) =
      fun x => (Real.sqrt (v : ℝ)) ^ 4 * x ^ 4 := funext fun x => by ring
  rw [heq]
  exact integrable_pow_four_gaussianReal_std.const_mul _

private lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = C4 * (v : ℝ) ^ 2 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp [Real.sq_sqrt v.coe_nonneg]
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ => (Real.sqrt (v : ℝ) * x) ^ 4) =
      fun x => (v : ℝ) ^ 2 * x ^ 4 := funext fun x => by
    have hsq : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
    calc (Real.sqrt (v : ℝ) * x) ^ 4 = (Real.sqrt (v : ℝ) ^ 2) ^ 2 * x ^ 4 := by ring
      _ = (v : ℝ) ^ 2 * x ^ 4 := by rw [hsq]
  rw [heq, integral_const_mul]
  unfold C4
  ring

private lemma integral_sq_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  have hmem : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  rw [variance_eq_integral hmem.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

private lemma integral_indicator_abs_le_gaussianReal (v : ℝ≥0) (δ : ℝ) :
    ∫ x : ℝ, ({y : ℝ | |y| ≤ δ}).indicator (fun y => y) x ∂gaussianReal 0 v = 0 := by
  have hmap : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := v))
  have hneg : ∫ x : ℝ, ({y : ℝ | |y| ≤ δ}).indicator (fun y => y) x ∂gaussianReal 0 v =
      ∫ x : ℝ, -({y : ℝ | |y| ≤ δ}).indicator (fun y => y) x ∂gaussianReal 0 v := by
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop)]
    · apply integral_congr_ae
      filter_upwards with x
      by_cases hx : |x| ≤ δ
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    · exact (measurable_id.indicator (measurableSet_le measurable_abs measurable_const)).aestronglyMeasurable
  rw [integral_neg] at hneg
  linarith

private lemma integral_indicator_abs_gt_one_le (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) x ∂gaussianReal 0 v ≤
      C4 * (v : ℝ) ^ 2 / δ ^ 4 := by
  have h1 : Integrable (({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ))) (gaussianReal 0 v) :=
    (integrable_const 1).indicator (measurableSet_lt measurable_const measurable_abs)
  have h2 : Integrable (fun x : ℝ => x ^ 4 / δ ^ 4) (gaussianReal 0 v) :=
    (integrable_pow_four_gaussianReal v).div_const _
  calc ∫ x : ℝ, ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) x ∂gaussianReal 0 v
      ≤ ∫ x : ℝ, x ^ 4 / δ ^ 4 ∂gaussianReal 0 v := by
        apply integral_mono h1 h2
        intro x
        by_cases hx : δ < |x|
        · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | δ < |y|} from hx), one_le_div (by positivity)]
          have hpow : δ ^ 4 ≤ |x| ^ 4 := pow_le_pow_left₀ hδ.le hx.le 4
          have habs4 : |x| ^ 4 = x ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          simpa [habs4] using hpow
        · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | δ < |y|} from hx)]
          positivity
    _ = (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) / δ ^ 4 := integral_div _ _
    _ = C4 * (v : ℝ) ^ 2 / δ ^ 4 := by rw [integral_pow_four_gaussianReal]

private lemma integral_indicator_abs_gt_sq_le (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) x ∂gaussianReal 0 v ≤
      C4 * (v : ℝ) ^ 2 / δ ^ 2 := by
  have hsq_int : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h1 : Integrable (({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2)) (gaussianReal 0 v) :=
    hsq_int.indicator (measurableSet_lt measurable_const measurable_abs)
  have h2 : Integrable (fun x : ℝ => x ^ 4 / δ ^ 2) (gaussianReal 0 v) :=
    (integrable_pow_four_gaussianReal v).div_const _
  calc ∫ x : ℝ, ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) x ∂gaussianReal 0 v
      ≤ ∫ x : ℝ, x ^ 4 / δ ^ 2 ∂gaussianReal 0 v := by
        apply integral_mono h1 h2
        intro x
        by_cases hx : δ < |x|
        · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | δ < |y|} from hx), le_div_iff₀ (by positivity)]
          have hpow : δ ^ 2 ≤ x ^ 2 := by
            have := pow_le_pow_left₀ hδ.le hx.le 2
            simpa [sq_abs] using this
          nlinarith [sq_nonneg x]
        · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | δ < |y|} from hx)]
          positivity
    _ = (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) / δ ^ 2 := integral_div _ _
    _ = C4 * (v : ℝ) ^ 2 / δ ^ 2 := by rw [integral_pow_four_gaussianReal]

-- ### 3. 1D Taylor expansion with integral remainder and chain rule for `G (u, b) = F (u, b^2)`

private lemma contDiffAt_deriv {g : ℝ → ℝ} {x : ℝ} {m n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n g x) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (deriv g) x :=
  (h.fderiv_right hmn).clm_apply contDiffAt_const

private lemma taylor_integral_remainder {g : ℝ → ℝ} {b Δ : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g (b + t * Δ)) :
    g (b + Δ) - g b - Δ * deriv g b - (1 / 2) * Δ ^ 2 * deriv (deriv g) b =
      Δ ^ 2 * ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * (deriv (deriv g) (b + t * Δ) - deriv (deriv g) b) := by
  let φ : ℝ → ℝ := fun t => g (b + t * Δ) + (1 - t) * Δ * deriv g (b + t * Δ)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt φ ((1 - t) * Δ ^ 2 * deriv (deriv g) (b + t * Δ)) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hcd : ContDiffAt ℝ 2 g (b + t * Δ) := hg t ht
    have hlin : HasDerivAt (fun s : ℝ => b + s * Δ) Δ t := by
      have := ((hasDerivAt_id t).mul_const Δ).const_add b
      exact this.congr_deriv (by ring)
    have hd1 : HasDerivAt g (deriv g (b + t * Δ)) (b + t * Δ) :=
      (hcd.differentiableAt (by norm_num)).hasDerivAt
    have hd2 : HasDerivAt (deriv g) (deriv (deriv g) (b + t * Δ)) (b + t * Δ) :=
      ((contDiffAt_deriv hcd (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hcomp1 : HasDerivAt (fun s => g (b + s * Δ)) (deriv g (b + t * Δ) * Δ) t :=
      HasDerivAt.comp (h₂ := g) (h := fun s : ℝ => b + s * Δ) t hd1 hlin
    have hcomp2 : HasDerivAt (fun s => deriv g (b + s * Δ))
        (deriv (deriv g) (b + t * Δ) * Δ) t :=
      HasDerivAt.comp (h₂ := deriv g) (h := fun s : ℝ => b + s * Δ) t hd2 hlin
    have hcoef : HasDerivAt (fun s : ℝ => (1 - s) * Δ) (-Δ) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const Δ
      exact this.congr_deriv (by ring)
    have hprod := hcoef.mul hcomp2
    have hsum := hcomp1.add hprod
    exact hsum.congr_deriv (by ring)
  have hcont_g2 : ContinuousOn (fun t : ℝ => deriv (deriv g) (b + t * Δ)) (uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro t ht
    have hcd : ContDiffAt ℝ 2 g (b + t * Δ) := hg t ht
    have hc : ContinuousAt (deriv (deriv g)) (b + t * Δ) :=
      (contDiffAt_deriv (contDiffAt_deriv hcd (m := 1) (by norm_num)) (m := 0) (by norm_num)).continuousAt
    have hlin_c : ContinuousAt (fun s : ℝ => b + s * Δ) t := by fun_prop
    exact (ContinuousAt.comp (g := deriv (deriv g)) (f := fun s : ℝ => b + s * Δ) hc hlin_c).continuousWithinAt
  have hint1 : IntervalIntegrable (fun t : ℝ => (1 - t) * Δ ^ 2 * deriv (deriv g) (b + t * Δ))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).mul hcont_g2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
  have hphi0 : φ 0 = g b + Δ * deriv g b := by simp [φ]
  have hphi1 : φ 1 = g (b + Δ) := by simp [φ]
  rw [hphi1, hphi0] at hftc
  have hhalf : ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) = (1 / 2 : ℝ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun t : ℝ => t - t ^ 2 / 2) (f' := fun t : ℝ => 1 - t)
      (fun t _ => ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
      ((continuousOn_const.sub continuousOn_id).intervalIntegrable)
    norm_num at h
    exact h
  have hsub : Δ ^ 2 * ∫ t in (0 : ℝ)..(1 : ℝ),
        (1 - t) * (deriv (deriv g) (b + t * Δ) - deriv (deriv g) b) =
      (∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * Δ ^ 2 * deriv (deriv g) (b + t * Δ)) -
      (1 / 2) * Δ ^ 2 * deriv (deriv g) b := by
    have hsplit : (fun t : ℝ => (1 - t) * (deriv (deriv g) (b + t * Δ) - deriv (deriv g) b)) =
        fun t => (1 - t) * deriv (deriv g) (b + t * Δ) - (1 - t) * deriv (deriv g) b := by
      funext t; ring
    rw [hsplit, intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_mul_const, hhalf]
      have hconst : Δ ^ 2 * ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * deriv (deriv g) (b + t * Δ) =
          ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * Δ ^ 2 * deriv (deriv g) (b + t * Δ) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext t; ring
      rw [mul_sub, hconst]; ring
    · exact ((continuousOn_const.sub continuousOn_id).mul hcont_g2).intervalIntegrable
    · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
  rw [hsub, hftc]
  ring

private lemma generator_squareCoef_eq {F : ℝ × ℝ → ℝ} {u b : ℝ}
    (hF : ContDiffAt ℝ 2 F (u, b ^ 2)) :
    deriv (fun v => F (v, b ^ 2)) u +
      (1 / 2) * deriv (fun h => deriv (fun z => F (u, z ^ 2)) h) b =
    generator squareCoef F u (b ^ 2) := by
  have hF_x : ContDiffAt ℝ 2 (fun x : ℝ => F (u, x)) (b ^ 2) :=
    hF.comp (b ^ 2) (contDiffAt_const.prodMk contDiffAt_id)
  have hF_x_ev : ∀ᶠ z in 𝓝 b, ContDiffAt ℝ 2 (fun x : ℝ => F (u, x)) (z ^ 2) := by
    have hopen : ∀ᶠ p in 𝓝 (u, b ^ 2), ContDiffAt ℝ 2 F p := hF.eventually (by decide)
    have hcont : ContinuousAt (fun z : ℝ => (u, z ^ 2)) b := by fun_prop
    filter_upwards [hcont.eventually hopen] with z hz
    exact hz.comp (z ^ 2) (contDiffAt_const.prodMk contDiffAt_id)
  have hd1_ev : ∀ᶠ z in 𝓝 b,
      deriv (fun w => F (u, w ^ 2)) z = 2 * z * deriv (fun x => F (u, x)) (z ^ 2) := by
    filter_upwards [hF_x_ev] with z hz
    have h1 : HasDerivAt (fun x : ℝ => F (u, x)) (deriv (fun x => F (u, x)) (z ^ 2)) (z ^ 2) :=
      (hz.differentiableAt (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z :=
      (hasDerivAt_pow 2 z).congr_deriv (by norm_num)
    have hcomp : HasDerivAt (fun w : ℝ => F (u, w ^ 2)) (deriv (fun x : ℝ => F (u, x)) (z ^ 2) * (2 * z)) z :=
      HasDerivAt.comp (h₂ := fun x : ℝ => F (u, x)) (h := fun w : ℝ => w ^ 2) z h1 h2
    rw [hcomp.deriv]
    ring
  have hd2_eq : deriv (fun h => deriv (fun z => F (u, z ^ 2)) h) b =
      deriv (fun z => 2 * z * deriv (fun x => F (u, x)) (z ^ 2)) b :=
    Filter.EventuallyEq.deriv_eq hd1_ev
  have hd_fx : HasDerivAt (deriv (fun x : ℝ => F (u, x)))
      (deriv (fun h => deriv (fun x => F (u, x)) h) (b ^ 2)) (b ^ 2) :=
    ((contDiffAt_deriv hF_x (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * b) b :=
    (hasDerivAt_pow 2 b).congr_deriv (by norm_num)
  have hprod : HasDerivAt (fun z : ℝ => 2 * z * deriv (fun x => F (u, x)) (z ^ 2))
      (2 * deriv (fun x => F (u, x)) (b ^ 2) +
        4 * b ^ 2 * deriv (fun h => deriv (fun x => F (u, x)) h) (b ^ 2)) b := by
    have h2z : HasDerivAt (fun z : ℝ => 2 * z) 2 b :=
      ((hasDerivAt_id b).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun z : ℝ => deriv (fun x : ℝ => F (u, x)) (z ^ 2))
        (deriv (fun h => deriv (fun x => F (u, x)) h) (b ^ 2) * (2 * b)) b :=
      HasDerivAt.comp (h₂ := deriv (fun x : ℝ => F (u, x))) (h := fun z : ℝ => z ^ 2) b hd_fx hsq
    exact (h2z.mul hcomp).congr_deriv (by ring)
  rw [hd2_eq, hprod.deriv]
  unfold generator squareCoef
  have hsqrt : (2 * Real.sqrt (b ^ 2)) ^ 2 / 2 = 2 * b ^ 2 := by
    have hnonneg : 0 ≤ b ^ 2 := sq_nonneg b
    calc (2 * Real.sqrt (b ^ 2)) ^ 2 / 2 = 4 * (Real.sqrt (b ^ 2)) ^ 2 / 2 := by ring
      _ = 4 * b ^ 2 / 2 := by rw [Real.sq_sqrt hnonneg]
      _ = 2 * b ^ 2 := by ring
  rw [hsqrt]
  ring

-- ### 4. Independence of Brownian increments from `past t` and Riemann-sum helper

private lemma indepFun_increment_of_past {W : Measure Paths} (hW : wiener W)
    {t h : ℝ≥0} {X : Paths → ℝ} (hX : @Measurable Paths ℝ (past t) inferInstance X)
    {g : ℝ → ℝ} (hg : Measurable g) :
    IndepFun X (fun w : Paths => g (w (t + h) - w t)) W := by
  have hind := hW.indepFun_shift t
  have hind' : IndepFun (fun (w : Paths) (u : Iic t) => w u.val)
      (fun (w : Paths) => g (w (t + h) - w t)) W := by
    have h1 := hind.symm
    exact h1.comp measurable_id (hg.comp (measurable_pi_apply h))
  have hcomap : MeasurableSpace.comap (fun (w : Paths) (u : Iic t) => w u.val) inferInstance =
      past t := by
    unfold past
    change MeasurableSpace.comap (fun (w : Paths) (u : Iic t) => w u.val)
      (⨆ u : Iic t, MeasurableSpace.comap (fun f : (v : Iic t) → ℝ => f u) inferInstance) = _
    rw [MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  rw [IndepFun_iff_Indep] at hind' ⊢
  refine indep_of_indep_of_le_left hind' ?_
  rw [hcomap, ← measurable_iff_comap_le]
  exact hX

private lemma hasLaw_increment {W : Measure Paths} (hW : wiener W) (t h : ℝ≥0) :
    HasLaw (fun w : Paths => w (t + h) - w t) (gaussianReal 0 h) W := by
  have hshift := hW.shift t
  simpa using hshift.hasLaw_eval h

private lemma tendsto_left_riemann_sum {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ =>
      let h := (b - a) / ((N : ℝ) + 1)
      ∑ k ∈ Finset.range (N + 1), h * f (a + (k : ℝ) * h))
      atTop (𝓝 (∫ u in a..b, f u)) := by
  have hf_uc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hba : a = b
  · refine ⟨0, fun N _ => ?_⟩
    subst hba
    simp [hε]
  · have hL_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab hba)
    rw [Metric.uniformContinuousOn_iff] at hf_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_uc (ε / (2 * (b - a))) (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N₀, fun N hN => ?_⟩
    let h : ℝ := (b - a) / ((N : ℝ) + 1)
    have hh_pos : 0 < h := div_pos hL_pos (by positivity)
    have hh_lt : h < δ := by
      have hN' : (b - a) / δ < (N : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hδ_pos).mp hN'
        linarith)
    have hint_split : ∫ u in a..b, f u =
        ∑ k ∈ Finset.range (N + 1), ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u := by
      have hsub : ∀ m : ℕ, ∫ u in a..(a + (m : ℝ) * h), f u =
          ∑ k ∈ Finset.range m, ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ← ihm, intervalIntegral.integral_add_adjacent_intervals]
          · push_cast; rfl
          · exact hf.intervalIntegrable _ _
          · exact hf.intervalIntegrable _ _
      have htop : a + ((N + 1 : ℕ) : ℝ) * h = b := by
        dsimp [h]; push_cast; field_simp; ring
      rw [← htop, hsub (N + 1)]
    rw [Real.dist_eq, hint_split]
    dsimp only
    have hdiff : (∑ k ∈ Finset.range (N + 1), h * f (a + (k : ℝ) * h)) -
          (∑ k ∈ Finset.range (N + 1), ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u) =
        ∑ k ∈ Finset.range (N + 1),
          ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hdiff]
    have hbound_k : ∀ k ∈ Finset.range (N + 1),
        ‖∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ ≤
          (ε / (2 * (b - a))) * h := by
      intro k hk
      have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.mp hk)
      have hkh_le : a + (k : ℝ) * h ≤ a + ((k : ℝ) + 1) * h := by nlinarith
      have htop_le : a + ((k : ℝ) + 1) * h ≤ b := by
        dsimp [h]
        have h1 : ((k : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) ≤ ((N : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at h1
        linarith
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a + (k : ℝ) * h) (b := a + ((k : ℝ) + 1) * h) (C := ε / (2 * (b - a)))
        (f := fun u => f (a + (k : ℝ) * h) - f u) fun u hu => by
          rw [uIoc_of_le hkh_le] at hu
          have h1 : a + (k : ℝ) * h ∈ Icc a b := ⟨by linarith [show 0 ≤ (k : ℝ) * h by positivity], by linarith⟩
          have h2 : u ∈ Icc a b := ⟨by linarith [hu.1, show 0 ≤ (k : ℝ) * h by positivity], hu.2.trans htop_le⟩
          have hd : dist (a + (k : ℝ) * h) u < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.1])]
            linarith [hu.2]
          simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ _ h1 _ h2 hd).le
      rw [abs_of_nonneg (by linarith), show a + ((k : ℝ) + 1) * h - (a + (k : ℝ) * h) = h by ring] at hnorm
      exact hnorm
    calc |∑ k ∈ Finset.range (N + 1), ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)|
        = ‖∑ k ∈ Finset.range (N + 1), ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑ k ∈ Finset.range (N + 1), ‖∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (N + 1), (ε / (2 * (b - a))) * h := Finset.sum_le_sum hbound_k
      _ = ((N : ℝ) + 1) * ((ε / (2 * (b - a))) * h) := by simp
      _ = ε / 2 := by dsimp [h]; field_simp
      _ < ε := half_lt_self hε

private lemma filter_range_eq_range_card (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hdown : ∀ k₁ k₂, k₁ < k₂ → p k₂ → p k₁) :
    (Finset.range n).filter p = Finset.range ((Finset.range n).filter p).card := by
  set S := (Finset.range n).filter p
  have hsub : S ⊆ Finset.range S.card := by
    intro x hx
    rw [Finset.mem_range]
    have hlt_sub : Finset.range x ⊆ S.erase x := by
      intro y hy
      rw [Finset.mem_erase]
      have hyx : y < x := Finset.mem_range.mp hy
      have hx' := Finset.mem_filter.mp hx
      exact ⟨hyx.ne, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hyx (Finset.mem_range.mp hx'.1)),
        hdown y x hyx hx'.2⟩⟩
    have hc1 := Finset.card_le_card hlt_sub
    rw [Finset.card_range, Finset.card_erase_of_mem hx] at hc1
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

private lemma tendsto_truncated_riemann_sum {f : ℝ → ℝ} (hf : Continuous f)
    {a b c : ℝ} (ha : a ≤ c) (hc : c ≤ b) (hab : a < b) :
    Tendsto (fun N : ℕ =>
      let h := (b - a) / ((N : ℝ) + 1)
      ∑ k ∈ Finset.range (N + 1), if a + (k : ℝ) * h < c then h * f (a + (k : ℝ) * h) else 0)
      atTop (𝓝 (∫ u in a..c, f u)) := by
  have hf_uc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_rfl, hab.le⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hac : a = c
  · refine ⟨0, fun N _ => ?_⟩
    subst hac
    have hzero : ∀ k ∈ Finset.range (N + 1),
        (if a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1)) < a then
          ((b - a) / ((N : ℝ) + 1)) * f (a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1))) else 0) = 0 := by
      intro k _
      have hpos : 0 ≤ (k : ℝ) * ((b - a) / ((N : ℝ) + 1)) := by positivity
      rw [if_neg (by linarith)]
    rw [Real.dist_eq, Finset.sum_congr rfl hzero]
    simp [hε]
  · have hac_lt : a < c := lt_of_le_of_ne ha hac
    have hL_pos : 0 < b - a := sub_pos.mpr hab
    rw [Metric.uniformContinuousOn_iff] at hf_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_uc (ε / (4 * (b - a))) (div_pos hε (by positivity))
    let δ' : ℝ := min δ (ε / (4 * (M + 1)))
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ')
    refine ⟨N₀, fun N hN => ?_⟩
    let h : ℝ := (b - a) / ((N : ℝ) + 1)
    have hh_pos : 0 < h := div_pos hL_pos (by positivity)
    have hh_lt : h < δ' := by
      have hN' : (b - a) / δ' < (N : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hδ'_pos).mp hN'
        linarith)
    have hh_δ : h < δ := lt_of_lt_of_le hh_lt (min_le_left _ _)
    have hh_M : h * M < ε / 4 := by
      have h1 : h < ε / (4 * (M + 1)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
      have h2 : h * (4 * (M + 1)) < ε := (lt_div_iff₀ (by positivity)).mp h1
      nlinarith
    -- Number of grid points strictly below `c`
    let m : ℕ := ((Finset.range (N + 1)).filter (fun k : ℕ => a + (k : ℝ) * h < c)).card
    have hfilter_eq : (Finset.range (N + 1)).filter (fun k : ℕ => a + (k : ℝ) * h < c) = Finset.range m :=
      filter_range_eq_range_card (N + 1) (fun k : ℕ => a + (k : ℝ) * h < c) fun k₁ k₂ hlt hk2 => by
        have hk12 : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hlt
        nlinarith
    have hm_le : m ≤ N + 1 := by
      have : Finset.range m ⊆ Finset.range (N + 1) := by
        rw [← hfilter_eq]; exact Finset.filter_subset _ _
      have := Finset.card_le_card this
      simpa using this
    have hm_pos : 0 < m := by
      have h0 : 0 ∈ Finset.range m := by
        rw [← hfilter_eq, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.succ_pos N, by simpa using hac_lt⟩
      exact Finset.mem_range.mp h0
    have hsum_eq : (∑ k ∈ Finset.range (N + 1), if a + (k : ℝ) * h < c then h * f (a + (k : ℝ) * h) else 0) =
        ∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h) := by
      rw [← Finset.sum_filter, hfilter_eq]
    have ham_lt : a + ((m - 1 : ℕ) : ℝ) * h < c := by
      have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      rw [← hfilter_eq, Finset.mem_filter] at hmem
      exact hmem.2
    have hcm_le : c ≤ a + (m : ℝ) * h := by
      by_cases hfull : m = N + 1
      · rw [hfull]
        have htop : a + ((N + 1 : ℕ) : ℝ) * h = b := by dsimp [h]; push_cast; field_simp; ring
        rw [htop]; exact hc
      · have hnot : m ∉ Finset.range m := by simp
        rw [← hfilter_eq, Finset.mem_filter, Finset.mem_range] at hnot
        push Not at hnot
        exact hnot (by omega)
    have ham_le_b : a + (m : ℝ) * h ≤ b := by
      have htop : a + ((N + 1 : ℕ) : ℝ) * h = b := by dsimp [h]; push_cast; field_simp; ring
      have hmr : (m : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast hm_le
      nlinarith
    have hgap : a + (m : ℝ) * h - c ≤ h := by
      have h1 : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        have : m = (m - 1) + 1 := by omega
        exact_mod_cast this
      rw [h1]
      linarith
    have hint_m : ∫ u in a..(a + (m : ℝ) * h), f u =
        ∑ k ∈ Finset.range m, ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u := by
      clear hfilter_eq hm_le hm_pos hsum_eq ham_lt hcm_le ham_le_b hgap
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ← ihm, intervalIntegral.integral_add_adjacent_intervals]
        · push_cast; rfl
        · exact hf.intervalIntegrable _ _
        · exact hf.intervalIntegrable _ _
    have hsplit_int : ∫ u in a..(a + (m : ℝ) * h), f u =
        (∫ u in a..c, f u) + ∫ u in c..(a + (m : ℝ) * h), f u :=
      (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)).symm
    have htail_norm : ‖∫ u in c..(a + (m : ℝ) * h), f u‖ ≤ M * h := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c)
        (b := a + (m : ℝ) * h) (C := M) (f := f) fun u hu => by
          rw [uIoc_of_le hcm_le] at hu
          exact hM u ⟨ha.trans hu.1.le, hu.2.trans ham_le_b⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hcm_le)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hgap hM0)
    have hriem_norm : ‖(∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) -
          ∫ u in a..(a + (m : ℝ) * h), f u‖ ≤ ε / 4 := by
      rw [hint_m, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range m,
          h * f (a + (k : ℝ) * h) - ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u =
          ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u) := by
        intro k _
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [Finset.sum_congr rfl hterm]
      have hbk : ∀ k ∈ Finset.range m,
          ‖∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ ≤
            (ε / (4 * (b - a))) * h := by
        intro k hk
        have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
        have hkh_le : a + (k : ℝ) * h ≤ a + ((k : ℝ) + 1) * h := by nlinarith
        have htop_le : a + ((k : ℝ) + 1) * h ≤ b := by nlinarith
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := a + (k : ℝ) * h) (b := a + ((k : ℝ) + 1) * h) (C := ε / (4 * (b - a)))
          (f := fun u => f (a + (k : ℝ) * h) - f u) fun u hu => by
            rw [uIoc_of_le hkh_le] at hu
            have h1 : a + (k : ℝ) * h ∈ Icc a b := ⟨by linarith [show 0 ≤ (k : ℝ) * h by positivity], by linarith⟩
            have h2 : u ∈ Icc a b := ⟨by linarith [hu.1, show 0 ≤ (k : ℝ) * h by positivity], hu.2.trans htop_le⟩
            have hd : dist (a + (k : ℝ) * h) u < δ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.1])]
              linarith [hu.2]
            simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ _ h1 _ h2 hd).le
        rw [abs_of_nonneg (by linarith), show a + ((k : ℝ) + 1) * h - (a + (k : ℝ) * h) = h by ring] at hnorm
        exact hnorm
      calc ‖∑ k ∈ Finset.range m, ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖
          ≤ ∑ k ∈ Finset.range m, ‖∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range m, (ε / (4 * (b - a))) * h := Finset.sum_le_sum hbk
        _ = (m : ℝ) * ((ε / (4 * (b - a))) * h) := by simp
        _ ≤ ((N : ℝ) + 1) * ((ε / (4 * (b - a))) * h) := by
            have hmr : (m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hm_le
            exact mul_le_mul_of_nonneg_right hmr (by positivity)
        _ = ε / 4 := by dsimp [h]; field_simp
    dsimp only
    rw [Real.dist_eq, hsum_eq]
    have htri : (∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) - ∫ u in a..c, f u =
        ((∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) - ∫ u in a..(a + (m : ℝ) * h), f u) +
        ∫ u in c..(a + (m : ℝ) * h), f u := by
      rw [hsplit_int]; ring
    rw [htri, ← Real.norm_eq_abs]
    calc ‖((∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) - ∫ u in a..(a + (m : ℝ) * h), f u) +
            ∫ u in c..(a + (m : ℝ) * h), f u‖
        ≤ ‖(∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) - ∫ u in a..(a + (m : ℝ) * h), f u‖ +
          ‖∫ u in c..(a + (m : ℝ) * h), f u‖ := norm_add_le _ _
      _ ≤ ε / 4 + M * h := add_le_add hriem_norm htail_norm
      _ < ε / 4 + ε / 4 := by linarith
      _ < ε := by linarith


-- ### 5. Smooth box extension and clamped derivatives

private def Gfun (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F (p.1, p.2 ^ 2)
private def Gufun (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun v => Gfun F (v, p.2)) p.1
private def Gbfun (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun z => Gfun F (p.1, z)) p.2
private def Gbbfun (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun h => deriv (fun z => Gfun F (p.1, z)) h) p.2
private def Ggenfun (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Gufun F p + (1 / 2) * Gbbfun F p

private def clampT (T : ℝ≥0) (u : ℝ) : ℝ := max 0 (min (T : ℝ) u)
private def clampB (B : ℝ) (b : ℝ) : ℝ := max (-B) (min B b)

private def Gclfun (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Gfun F (clampT T p.1, clampB B p.2)
private def Gbclfun (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Gbfun F (clampT T p.1, clampB B p.2)
private def Gbbclfun (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Gbbfun F (clampT T p.1, clampB B p.2)
private def GLclfun (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Ggenfun F (clampT T p.1, clampB B p.2)

private lemma clampT_mem (T : ℝ≥0) (u : ℝ) : clampT T u ∈ Icc (0 : ℝ) (T : ℝ) :=
  ⟨le_max_left _ _, max_le T.coe_nonneg (min_le_left _ _)⟩

private lemma clampT_eq {T : ℝ≥0} {u : ℝ} (hu1 : 0 ≤ u) (hu2 : u ≤ (T : ℝ)) :
    clampT T u = u := by
  simp [clampT, min_eq_right hu2, max_eq_right hu1]

private lemma clampB_mem {B : ℝ} (hB : 0 ≤ B) (b : ℝ) : clampB B b ∈ Icc (-B) B :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampB_eq {B b : ℝ} (hb : |b| ≤ B) : clampB B b = b := by
  rcases abs_le.mp hb with ⟨h1, h2⟩
  simp [clampB, min_eq_right h2, max_eq_right h1]

private lemma continuous_clamp (T : ℝ≥0) (B : ℝ) :
    Continuous (fun p : ℝ × ℝ => (clampT T p.1, clampB B p.2)) := by
  unfold clampT clampB
  fun_prop

private structure SmoothBox (T : ℝ≥0) (R : ℝ) (F : ℝ × ℝ → ℝ) where
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  B : ℝ
  hB_eq : B = Real.sqrt R + r₀
  hB_pos : 0 < B
  hQ_smooth : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B, ContDiffAt ℝ 2 F (p.1, p.2 ^ 2)
  hG_smooth : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B, ContDiffAt ℝ 2 (Gfun F) p
  hGgen_eq : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B,
    Ggenfun F p = generator squareCoef F p.1 (p.2 ^ 2)
  hG_cont : ContinuousOn (Gfun F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  hGu_cont : ContinuousOn (Gufun F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  hGb_cont : ContinuousOn (Gbfun F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  hGbb_cont : ContinuousOn (Gbbfun F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  hGgen_cont : ContinuousOn (Ggenfun F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  MG : ℝ
  ML : ℝ
  Mb : ℝ
  Mbb : ℝ
  hMG0 : 0 ≤ MG
  hML0 : 0 ≤ ML
  hMb0 : 0 ≤ Mb
  hMbb0 : 0 ≤ Mbb
  hGcl_cont : Continuous (Gclfun T B F)
  hGbcl_cont : Continuous (Gbclfun T B F)
  hGbbcl_cont : Continuous (Gbbclfun T B F)
  hGLcl_cont : Continuous (GLclfun T B F)
  hGcl_bound : ∀ p : ℝ × ℝ, ‖Gclfun T B F p‖ ≤ MG
  hGbcl_bound : ∀ p : ℝ × ℝ, ‖Gbclfun T B F p‖ ≤ Mb
  hGbbcl_bound : ∀ p : ℝ × ℝ, ‖Gbbclfun T B F p‖ ≤ Mbb
  hGLcl_bound : ∀ p : ℝ × ℝ, ‖GLclfun T B F p‖ ≤ ML

private lemma exists_smooth_box (T : ℝ≥0) {R : ℝ} (hR : 0 < R) (F : ℝ × ℝ → ℝ)
    (hF : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), ∀ x ∈ Icc (0 : ℝ) R, ContDiffAt ℝ 2 F (s, x)) :
    Nonempty (SmoothBox T R F) := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (0 : ℝ) R
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF_open : IsOpen {p : ℝ × ℝ | ContDiffAt ℝ 2 F p} := by
    rw [isOpen_iff_eventually]
    intro p hp
    exact (show ContDiffAt ℝ 2 F p from hp).eventually (by decide)
  have hK_sub : K ⊆ {p : ℝ × ℝ | ContDiffAt ℝ 2 F p} := fun ⟨s, x⟩ ⟨hs, hx⟩ => hF s hs x hx
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK_comp.exists_thickening_subset_open hF_open hK_sub
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
  have hbox_smooth : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), ∀ x ∈ Icc (0 : ℝ) (R + δ₁),
      ContDiffAt ℝ 2 F (u, x) := by
    intro u hu x hx
    apply hδ₀_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨(u, min x R), ⟨hu, ⟨le_min hx.1 hR.le, min_le_right x R⟩⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    by_cases hxR : x ≤ R
    · rw [min_eq_left hxR, sub_self, abs_zero]; exact hδ₀_pos
    · push Not at hxR
      rw [min_eq_right hxR.le, abs_of_nonneg (by linarith)]
      have hx2 : x ≤ R + δ₀ / 2 := hx.2
      linarith
  let r₀ : ℝ := min 1 (δ₁ / (2 * Real.sqrt R + 2))
  have hr₀_pos : 0 < r₀ := lt_min one_pos (div_pos hδ₁_pos (by positivity))
  let B : ℝ := Real.sqrt R + r₀
  have hB_pos : 0 < B := add_pos (Real.sqrt_pos.mpr hR) hr₀_pos
  have hB_sq : B ^ 2 ≤ R + δ₁ := by
    have hr1 : r₀ ≤ 1 := min_le_left _ _
    have hr2 : r₀ ≤ δ₁ / (2 * Real.sqrt R + 2) := min_le_right _ _
    have hden : (0 : ℝ) < 2 * Real.sqrt R + 2 := by positivity
    have hmul : r₀ * (2 * Real.sqrt R + 2) ≤ δ₁ := (le_div_iff₀ hden).mp hr2
    have hsqR : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR.le
    dsimp [B]
    nlinarith [sq_nonneg r₀]
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_smooth : ∀ p ∈ Q, ContDiffAt ℝ 2 F (p.1, p.2 ^ 2) := by
    rintro ⟨u, b⟩ ⟨hu, hb⟩
    have hbsq : b ^ 2 ≤ B ^ 2 := by
      have habs : |b| ≤ B := abs_le.mpr hb
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) habs 2
    exact hbox_smooth u hu (b ^ 2) ⟨sq_nonneg b, hbsq.trans hB_sq⟩
  have hG_smooth : ∀ p ∈ Q, ContDiffAt ℝ 2 (Gfun F) p := fun p hp =>
    (hQ_smooth p hp).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.pow 2))
  have hGgen_eq : ∀ p ∈ Q, Ggenfun F p = generator squareCoef F p.1 (p.2 ^ 2) :=
    fun p hp => generator_squareCoef_eq (hQ_smooth p hp)
  have hG_cont : ContinuousOn (Gfun F) Q := fun p hp => (hG_smooth p hp).continuousAt.continuousWithinAt
  have hGu_cont : ContinuousOn (Gufun F) Q := by
    intro p hp
    have hcd := hG_smooth p hp
    have hev : Gufun F =ᶠ[𝓝 p] fun q => fderiv ℝ (Gfun F) q (1, 0) := by
      filter_upwards [hcd.eventually (by decide)] with q hq
      have hlin : HasDerivAt (fun v : ℝ => (v, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1 hlin).deriv
    have hc : ContinuousAt (fun q => fderiv ℝ (Gfun F) q (1, 0)) p :=
      (hcd.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact (hc.congr hev.symm).continuousWithinAt
  have hGb_cont : ContinuousOn (Gbfun F) Q := by
    intro p hp
    have hcd := hG_smooth p hp
    have hev : Gbfun F =ᶠ[𝓝 p] fun q => fderiv ℝ (Gfun F) q (0, 1) := by
      filter_upwards [hcd.eventually (by decide)] with q hq
      have hlin : HasDerivAt (fun z : ℝ => (q.1, z)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2 hlin).deriv
    have hc : ContinuousAt (fun q => fderiv ℝ (Gfun F) q (0, 1)) p :=
      (hcd.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact (hc.congr hev.symm).continuousWithinAt
  have hGbb_cont : ContinuousOn (Gbbfun F) Q := by
    intro p hp
    have hcd := hG_smooth p hp
    have hev : Gbbfun F =ᶠ[𝓝 p] fun q =>
        (iteratedFDeriv ℝ 2 (Gfun F) q) ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))] := by
      filter_upwards [hcd.eventually (by decide)] with q hq
      have h1 : ∀ᶠ z in 𝓝 q.2, deriv (fun w => Gfun F (q.1, w)) z = fderiv ℝ (Gfun F) (q.1, z) (0, 1) := by
        have hcont_z : ContinuousAt (fun z : ℝ => (q.1, z)) q.2 := by fun_prop
        filter_upwards [hcont_z.eventually (hq.eventually (by decide))] with z hz
        have hlin : HasDerivAt (fun w : ℝ => (q.1, w)) ((0 : ℝ), (1 : ℝ)) z :=
          (hasDerivAt_const z q.1).prodMk (hasDerivAt_id z)
        exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z hlin).deriv
      dsimp only [Gbbfun]
      rw [Filter.EventuallyEq.deriv_eq h1]
      have hf2 : HasFDerivAt (fderiv ℝ (Gfun F)) (fderiv ℝ (fderiv ℝ (Gfun F)) q) q :=
        ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hlin : HasDerivAt (fun z : ℝ => (q.1, z)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      have hcomp : HasDerivAt (fun z => fderiv ℝ (Gfun F) (q.1, z) (0, 1))
          ((fderiv ℝ (fderiv ℝ (Gfun F)) q (0, 1)) (0, 1)) q.2 := by
        have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt (x := fderiv ℝ (Gfun F) q)
        exact (hclm.comp q hf2).comp_hasDerivAt q.2 hlin
      rw [hcomp.deriv, iteratedFDeriv_two_apply]
      rfl
    have hc : ContinuousAt (fun q =>
        (iteratedFDeriv ℝ 2 (Gfun F) q) ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))]) p :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ
        ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))]).continuous.continuousAt).comp
        (hcd.continuousAt_iteratedFDeriv (by norm_num))
    exact (hc.congr hev.symm).continuousWithinAt
  have hGgen_cont : ContinuousOn (Ggenfun F) Q :=
    hGu_cont.add (continuousOn_const.mul hGbb_cont)
  have hQ_zero : ((0 : ℝ), (0 : ℝ)) ∈ Q := ⟨⟨le_rfl, T.coe_nonneg⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨MG, hMG⟩ := hQ_comp.exists_bound_of_continuousOn hG_cont
  obtain ⟨ML, hML⟩ := hQ_comp.exists_bound_of_continuousOn hGgen_cont
  obtain ⟨Mb, hMb⟩ := hQ_comp.exists_bound_of_continuousOn hGb_cont
  obtain ⟨Mbb, hMbb⟩ := hQ_comp.exists_bound_of_continuousOn hGbb_cont
  have hcl_mem : ∀ p : ℝ × ℝ, (clampT T p.1, clampB B p.2) ∈ Q := fun p =>
    ⟨clampT_mem T p.1, clampB_mem hB_pos.le p.2⟩
  exact ⟨{
    r₀ := r₀
    hr₀_pos := hr₀_pos
    B := B
    hB_eq := rfl
    hB_pos := hB_pos
    hQ_smooth := hQ_smooth
    hG_smooth := hG_smooth
    hGgen_eq := hGgen_eq
    hG_cont := hG_cont
    hGu_cont := hGu_cont
    hGb_cont := hGb_cont
    hGbb_cont := hGbb_cont
    hGgen_cont := hGgen_cont
    MG := MG
    ML := ML
    Mb := Mb
    Mbb := Mbb
    hMG0 := le_trans (norm_nonneg _) (hMG (0, 0) hQ_zero)
    hML0 := le_trans (norm_nonneg _) (hML (0, 0) hQ_zero)
    hMb0 := le_trans (norm_nonneg _) (hMb (0, 0) hQ_zero)
    hMbb0 := le_trans (norm_nonneg _) (hMbb (0, 0) hQ_zero)
    hGcl_cont := hG_cont.comp_continuous (continuous_clamp T B) hcl_mem
    hGbcl_cont := hGb_cont.comp_continuous (continuous_clamp T B) hcl_mem
    hGbbcl_cont := hGbb_cont.comp_continuous (continuous_clamp T B) hcl_mem
    hGLcl_cont := hGgen_cont.comp_continuous (continuous_clamp T B) hcl_mem
    hGcl_bound := fun p => hMG _ (hcl_mem p)
    hGbcl_bound := fun p => hMb _ (hcl_mem p)
    hGbbcl_bound := fun p => hMbb _ (hcl_mem p)
    hGLcl_bound := fun p => hML _ (hcl_mem p)
  }⟩

-- ### 6. Discrete grid definitions, one-step error bound, and dominated convergence

private def hnn (s T : ℝ≥0) (N : ℕ) : ℝ≥0 := (T - s) / ((N : ℝ≥0) + 1)

private def tgrid (s T : ℝ≥0) (N k : ℕ) : ℝ≥0 := s + (k : ℝ≥0) * hnn s T N

private def stepDiff (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (s : ℝ≥0) (N k : ℕ) (w : Paths) : ℝ :=
  Gclfun T B F ((tgrid s T N (k + 1) : ℝ), w (tgrid s T N (k + 1))) -
    Gclfun T B F ((tgrid s T N k : ℝ), w (tgrid s T N k)) -
    (hnn s T N : ℝ) * GLclfun T B F ((tgrid s T N k : ℝ), w (tgrid s T N k))

private lemma hnn_coe {s T : ℝ≥0} (hs : s ≤ T) (N : ℕ) :
    (hnn s T N : ℝ) = ((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1) := by
  unfold hnn
  rw [NNReal.coe_div, NNReal.coe_sub hs, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]

private lemma tgrid_le {s T : ℝ≥0} (hs : s ≤ T) (N k : ℕ) (hk : k ≤ N + 1) :
    tgrid s T N k ≤ T := by
  unfold tgrid hnn
  have hmul : (k : ℝ≥0) * ((T - s) / ((N : ℝ≥0) + 1)) ≤ T - s := by
    have hk' : (k : ℝ≥0) ≤ (N : ℝ≥0) + 1 := by exact_mod_cast hk
    calc (k : ℝ≥0) * ((T - s) / ((N : ℝ≥0) + 1))
        ≤ ((N : ℝ≥0) + 1) * ((T - s) / ((N : ℝ≥0) + 1)) := mul_le_mul_of_nonneg_right hk' zero_le
      _ = T - s := mul_div_cancel₀ _ (by positivity)
  calc s + (k : ℝ≥0) * ((T - s) / ((N : ℝ≥0) + 1)) ≤ s + (T - s) := add_le_add le_rfl hmul
    _ = T := add_tsub_cancel_of_le hs

private lemma tgrid_top {s T : ℝ≥0} (hs : s ≤ T) (N : ℕ) : tgrid s T N (N + 1) = T := by
  unfold tgrid hnn
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity), add_tsub_cancel_of_le hs]

private lemma tgrid_succ (s T : ℝ≥0) (N k : ℕ) :
    tgrid s T N (k + 1) = tgrid s T N k + hnn s T N := by
  unfold tgrid
  push_cast
  ring

private lemma integrable_comp_hasLaw {W : Measure Paths} {Δ : Paths → ℝ} {v : ℝ≥0}
    (hlaw : HasLaw Δ (gaussianReal 0 v) W) {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 v)) :
    Integrable (fun w => g (Δ w)) W := by
  have hg' : Integrable g (W.map Δ) := by rwa [hlaw.map_eq]
  exact (integrable_map_measure hg'.aestronglyMeasurable hlaw.aemeasurable).mp hg'

private lemma integral_comp_hasLaw {W : Measure Paths} {Δ : Paths → ℝ} {v : ℝ≥0}
    (hlaw : HasLaw Δ (gaussianReal 0 v) W) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (gaussianReal 0 v)) :
    ∫ w, g (Δ w) ∂W = ∫ x, g x ∂gaussianReal 0 v :=
  hlaw.integral_comp hg

private lemma step_bound_aux {W : Measure Paths} (hW : wiener W)
    {T s : ℝ≥0} (hs_lt : s < T) {R : ℝ} (hR : 0 < R) {F : ℝ × ℝ → ℝ} (sb : SmoothBox T R F)
    {A' : Set Paths} (hA'_past : @MeasurableSet Paths (past s) A')
    (hA'_zero : ∀ w ∈ A', w 0 = 0)
    {ε δu δb δ : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_le_r₀ : δ ≤ sb.r₀)
    (hδ_lt_u : δ < δu) (hδ_lt_b : δ < δb)
    (hδu : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B,
      ∀ q ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B,
      dist p q < δu → dist (Gufun F p) (Gufun F q) < ε)
    (hδb : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B,
      ∀ q ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B,
      dist p q < δb → dist (Gbbfun F p) (Gbbfun F q) < ε)
    (N : ℕ) (hhδ : (hnn s T N : ℝ) ≤ δ) (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
    |∫ w, (A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}).indicator
        (stepDiff T sb.B F s N k) w ∂W| ≤
      2 * ε * (hnn s T N : ℝ) +
        ((2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML + ((T : ℝ) - (s : ℝ)) * sb.Mbb) * C4 / δ ^ 4 +
          (sb.Mbb / 2) * C4 / δ ^ 2) * (hnn s T N : ℝ) ^ 2 := by
  have : IsProbabilityMeasure W := hW.isGaussianProcess.isProbabilityMeasure
  have hs : s ≤ T := hs_lt.le
  have hL_pos : (0 : ℝ) < (T : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs_lt)
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B
  let E : Set Paths := A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}
  have hE_past : @MeasurableSet Paths (past (tgrid s T N k)) E :=
    (past_mono (le_self_add : s ≤ tgrid s T N k) A' hA'_past).inter
      ((measurableSet_lt_halt_past T (tgrid s T N k) R).preimage (measurable_squarePath_past _))
  have hE_borel : MeasurableSet E := past_le_borel _ _ hE_past
  have hk_le : k ≤ N + 1 := (Finset.mem_range.mp hk).le
  have hk1_le : k + 1 ≤ N + 1 := Finset.mem_range.mp hk
  let u₀ : ℝ := (tgrid s T N k : ℝ)
  let u₁ : ℝ := (tgrid s T N (k + 1) : ℝ)
  let h : ℝ := (hnn s T N : ℝ)
  have hh_pos : 0 < h := by
    dsimp [h]; rw [hnn_coe hs]; exact div_pos hL_pos (by positivity)
  have hu_diff : u₁ - u₀ = h := by
    dsimp [u₁, u₀, h]; rw [tgrid_succ s T N k, NNReal.coe_add]; ring
  have hu₀_mem : u₀ ∈ Icc (0 : ℝ) (T : ℝ) :=
    ⟨(tgrid s T N k).coe_nonneg, by exact_mod_cast tgrid_le hs N k hk_le⟩
  have hu₁_mem : u₁ ∈ Icc (0 : ℝ) (T : ℝ) :=
    ⟨(tgrid s T N (k + 1)).coe_nonneg, by exact_mod_cast tgrid_le hs N (k + 1) hk1_le⟩
  let Δ : Paths → ℝ := fun w => w (tgrid s T N k + hnn s T N) - w (tgrid s T N k)
  let b : Paths → ℝ := fun w => w (tgrid s T N k)
  let f1 : Paths → ℝ := fun w => E.indicator (fun w => Gbclfun T sb.B F (u₁, b w)) w
  let g1 : ℝ → ℝ := fun x => ({y : ℝ | |y| ≤ δ}).indicator (fun y => y) x
  let f2 : Paths → ℝ := fun w => E.indicator (fun w => (1 / 2) * Gbbclfun T sb.B F (u₀, b w)) w
  let g2 : ℝ → ℝ := fun x => x ^ 2 - h
  have hf1_past : @Measurable Paths ℝ (past (tgrid s T N k)) inferInstance f1 :=
    (sb.hGbcl_cont.measurable.comp (measurable_const.prodMk (measurable_eval_past le_rfl))).indicator hE_past
  have hf2_past : @Measurable Paths ℝ (past (tgrid s T N k)) inferInstance f2 :=
    (measurable_const.mul (sb.hGbbcl_cont.measurable.comp
      (measurable_const.prodMk (measurable_eval_past le_rfl)))).indicator hE_past
  have hg1_meas : Measurable g1 :=
    measurable_id.indicator (measurableSet_le measurable_abs measurable_const)
  have hg2_meas : Measurable g2 := (measurable_id.pow_const 2).sub measurable_const
  have hlawΔ : HasLaw Δ (gaussianReal 0 (hnn s T N)) W := hasLaw_increment hW (tgrid s T N k) (hnn s T N)
  have hΔ_meas : Measurable Δ := (continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable
  have hmart1 : ∫ w, f1 w * g1 (Δ w) ∂W = 0 := by
    have hind := indepFun_increment_of_past hW (h := hnn s T N) hf1_past hg1_meas
    have hf1_m : AEStronglyMeasurable f1 W := (hf1_past.mono (past_le_borel _) le_rfl).aestronglyMeasurable
    have hg1_m : AEStronglyMeasurable (fun w => g1 (Δ w)) W := (hg1_meas.comp hΔ_meas).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hf1_m hg1_m]
    have h0 : ∫ w, g1 (Δ w) ∂W = 0 := by
      rw [integral_comp_hasLaw hlawΔ hg1_meas.aestronglyMeasurable]
      exact integral_indicator_abs_le_gaussianReal (hnn s T N) δ
    rw [h0, mul_zero]
  have hmart2 : ∫ w, f2 w * g2 (Δ w) ∂W = 0 := by
    have hind := indepFun_increment_of_past hW (h := hnn s T N) hf2_past hg2_meas
    have hf2_m : AEStronglyMeasurable f2 W := (hf2_past.mono (past_le_borel _) le_rfl).aestronglyMeasurable
    have hg2_m : AEStronglyMeasurable (fun w => g2 (Δ w)) W := (hg2_meas.comp hΔ_meas).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hf2_m hg2_m]
    have h0 : ∫ w, g2 (Δ w) ∂W = 0 := by
      rw [integral_comp_hasLaw hlawΔ hg2_meas.aestronglyMeasurable]
      dsimp [g2]
      have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (hnn s T N)) :=
        (memLp_id_gaussianReal 2).integrable_sq
      rw [integral_sub hsq (integrable_const h),
        integral_sq_gaussianReal, integral_const, probReal_univ, one_smul, sub_self]
    rw [h0, mul_zero]
  have hint_step : Integrable (E.indicator (stepDiff T sb.B F s N k)) W := by
    have hm : Measurable (stepDiff T sb.B F s N k) := by
      unfold stepDiff
      exact ((sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)).sub
        (sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable))).sub
        (measurable_const.mul (sb.hGLcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)))
    refine (Integrable.of_bound hm.aestronglyMeasurable (2 * sb.MG + h * sb.ML) (ae_of_all _ fun w => ?_)).indicator hE_borel
    have h1 := sb.hGcl_bound ((tgrid s T N (k + 1) : ℝ), w (tgrid s T N (k + 1)))
    have h2 := sb.hGcl_bound ((tgrid s T N k : ℝ), w (tgrid s T N k))
    have h3 := sb.hGLcl_bound ((tgrid s T N k : ℝ), w (tgrid s T N k))
    calc ‖stepDiff T sb.B F s N k w‖
        ≤ ‖Gclfun T sb.B F ((tgrid s T N (k + 1) : ℝ), w (tgrid s T N (k + 1))) -
            Gclfun T sb.B F ((tgrid s T N k : ℝ), w (tgrid s T N k))‖ +
          ‖h * GLclfun T sb.B F ((tgrid s T N k : ℝ), w (tgrid s T N k))‖ := norm_sub_le _ _
      _ ≤ (sb.MG + sb.MG) + h * sb.ML := by
          gcongr
          · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
          · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hh_pos.le]
            exact mul_le_mul_of_nonneg_left h3 hh_pos.le
      _ = 2 * sb.MG + h * sb.ML := by ring
  have hint_m1 : Integrable (fun w => f1 w * g1 (Δ w)) W := by
    have hm : Measurable (fun w => f1 w * g1 (Δ w)) :=
      (hf1_past.mono (past_le_borel _) le_rfl).mul (hg1_meas.comp hΔ_meas)
    refine Integrable.of_bound hm.aestronglyMeasurable (sb.Mb * δ) (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    have hf1b : ‖f1 w‖ ≤ sb.Mb := by
      by_cases hw : w ∈ E
      · simp only [f1, Set.indicator_of_mem hw]; exact sb.hGbcl_bound _
      · simp only [f1, Set.indicator_of_notMem hw, norm_zero]; exact sb.hMb0
    have hg1b : ‖g1 (Δ w)‖ ≤ δ := by
      rw [Real.norm_eq_abs]
      by_cases hx : |Δ w| ≤ δ
      · dsimp [g1]
        rw [Set.indicator_of_mem (show Δ w ∈ {y : ℝ | |y| ≤ δ} from hx)]
        exact hx
      · dsimp [g1]
        rw [Set.indicator_of_notMem (show Δ w ∉ {y : ℝ | |y| ≤ δ} from hx), abs_zero]
        exact hδ_pos.le
    exact mul_le_mul hf1b hg1b (norm_nonneg _) sb.hMb0
  have hΔ2_int : Integrable (fun w => (Δ w) ^ 2) W :=
    integrable_comp_hasLaw hlawΔ (memLp_id_gaussianReal 2).integrable_sq
  have hint_m2 : Integrable (fun w => f2 w * g2 (Δ w)) W := by
    have hm : Measurable (fun w => f2 w * g2 (Δ w)) :=
      (hf2_past.mono (past_le_borel _) le_rfl).mul (hg2_meas.comp hΔ_meas)
    have hdom : Integrable (fun w => (sb.Mbb / 2) * ((Δ w) ^ 2 + h)) W :=
      (hΔ2_int.add (integrable_const h)).const_mul (sb.Mbb / 2)
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    have hf2b : ‖f2 w‖ ≤ sb.Mbb / 2 := by
      by_cases hw : w ∈ E
      · simp only [f2, Set.indicator_of_mem hw, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have := sb.hGbbcl_bound (u₀, b w)
        rw [Real.norm_eq_abs] at this
        linarith
      · simp only [f2, Set.indicator_of_notMem hw, norm_zero]; have := sb.hMbb0; positivity
    have hg2b : ‖g2 (Δ w)‖ ≤ (Δ w) ^ 2 + h := by
      calc ‖(Δ w) ^ 2 - h‖ ≤ ‖(Δ w) ^ 2‖ + ‖h‖ := norm_sub_le _ _
        _ = (Δ w) ^ 2 + h := by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg hh_pos.le]
    exact mul_le_mul hf2b hg2b (norm_nonneg _) (by have := sb.hMbb0; positivity)
  have heq_sub : ∫ w, E.indicator (stepDiff T sb.B F s N k) w ∂W =
      ∫ w, (E.indicator (stepDiff T sb.B F s N k) w - f1 w * g1 (Δ w) - f2 w * g2 (Δ w)) ∂W := by
    have h12 : Integrable (fun w => E.indicator (stepDiff T sb.B F s N k) w - f1 w * g1 (Δ w)) W :=
      hint_step.sub hint_m1
    rw [integral_sub h12 hint_m2, integral_sub hint_step hint_m1,
      hmart1, hmart2, sub_zero, sub_zero]
  let K₀ : ℝ := 2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML + ((T : ℝ) - (s : ℝ)) * sb.Mbb
  have hK0_nn : 0 ≤ K₀ := by
    have := sb.hMG0; have := sb.hML0; have := sb.hMbb0; dsimp [K₀]; positivity
  let U : Paths → ℝ := fun w =>
    ε * h + ε * (Δ w) ^ 2 +
      K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) +
      (sb.Mbb / 2) * ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w)
  have hpt_bound : ∀ w : Paths,
      |E.indicator (stepDiff T sb.B F s N k) w - f1 w * g1 (Δ w) - f2 w * g2 (Δ w)| ≤ U w := by
    intro w
    by_cases hw : w ∈ E
    · have hw_tau : tgrid s T N k < halt T R (squarePath w) := hw.2
      have hw0 : w 0 = 0 := hA'_zero w hw.1
      have hy0 : squarePath w 0 < R := by change w 0 * w 0 < R; rw [hw0, mul_zero]; exact hR
      have hbw_sq : (b w) ^ 2 ≤ R := by
        simpa [b, sq, squarePath] using le_R_of_le_halt hy0 hw_tau.le
      have hbw_abs : |b w| ≤ Real.sqrt R := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hbw_sq
      have hbw_B : |b w| ≤ sb.B := by rw [sb.hB_eq]; linarith [sb.hr₀_pos]
      have hwt1 : w (tgrid s T N (k + 1)) = b w + Δ w := by
        dsimp [b, Δ]; rw [tgrid_succ s T N k]; ring
      simp only [Set.indicator_of_mem hw, f1, f2, g1, g2]
      by_cases hΔ : |Δ w| ≤ δ
      · have hbwΔ_B : |b w + Δ w| ≤ sb.B := by
          calc |b w + Δ w| ≤ |b w| + |Δ w| := abs_add_le _ _
            _ ≤ Real.sqrt R + sb.r₀ := add_le_add hbw_abs (hΔ.trans hδ_le_r₀)
            _ = sb.B := sb.hB_eq.symm
        have hGcl1 : Gclfun T sb.B F (u₁, w (tgrid s T N (k + 1))) = Gfun F (u₁, b w + Δ w) := by
          rw [hwt1]; simp [Gclfun, clampT_eq hu₁_mem.1 hu₁_mem.2, clampB_eq hbwΔ_B]
        have hGcl0 : Gclfun T sb.B F (u₀, b w) = Gfun F (u₀, b w) := by
          simp [Gclfun, clampT_eq hu₀_mem.1 hu₀_mem.2, clampB_eq hbw_B]
        have hGLcl0 : GLclfun T sb.B F (u₀, b w) = Gufun F (u₀, b w) + (1 / 2) * Gbbfun F (u₀, b w) := by
          simp [GLclfun, Ggenfun, clampT_eq hu₀_mem.1 hu₀_mem.2, clampB_eq hbw_B]
        have hGbcl1 : Gbclfun T sb.B F (u₁, b w) = Gbfun F (u₁, b w) := by
          simp [Gbclfun, clampT_eq hu₁_mem.1 hu₁_mem.2, clampB_eq hbw_B]
        have hGbbcl0 : Gbbclfun T sb.B F (u₀, b w) = Gbbfun F (u₀, b w) := by
          simp [Gbbclfun, clampT_eq hu₀_mem.1 hu₀_mem.2, clampB_eq hbw_B]
        have htime_bound : |Gfun F (u₁, b w) - Gfun F (u₀, b w) - h * Gufun F (u₀, b w)| ≤ ε * h := by
          have hderiv_v : ∀ v ∈ uIcc u₀ u₁, HasDerivAt (fun x => Gfun F (x, b w)) (Gufun F (v, b w)) v := by
            intro v hv
            rw [uIcc_of_le (by linarith : u₀ ≤ u₁)] at hv
            have hvQ : (v, b w) ∈ Q := ⟨⟨hu₀_mem.1.trans hv.1, hv.2.trans hu₁_mem.2⟩, abs_le.mp hbw_B⟩
            have hcd := (sb.hG_smooth (v, b w) hvQ).comp v (contDiffAt_id.prodMk contDiffAt_const)
            exact (hcd.differentiableAt (by norm_num)).hasDerivAt
          have hcont_v : ContinuousOn (fun v => Gufun F (v, b w)) (uIcc u₀ u₁) := by
            rw [uIcc_of_le (by linarith : u₀ ≤ u₁)]
            exact sb.hGu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun v hv =>
              ⟨⟨hu₀_mem.1.trans hv.1, hv.2.trans hu₁_mem.2⟩, abs_le.mp hbw_B⟩
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v hcont_v.intervalIntegrable
          have hsub_eq : Gfun F (u₁, b w) - Gfun F (u₀, b w) - h * Gufun F (u₀, b w) =
              ∫ v in u₀..u₁, (Gufun F (v, b w) - Gufun F (u₀, b w)) := by
            rw [intervalIntegral.integral_sub hcont_v.intervalIntegrable intervalIntegrable_const,
              hftc, intervalIntegral.integral_const, smul_eq_mul, hu_diff]
          rw [hsub_eq, ← Real.norm_eq_abs]
          have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := u₀) (b := u₁)
            (C := ε) (f := fun v => Gufun F (v, b w) - Gufun F (u₀, b w)) fun v hv => by
              rw [uIoc_of_le (by linarith : u₀ ≤ u₁)] at hv
              have hvQ : (v, b w) ∈ Q := ⟨⟨hu₀_mem.1.trans hv.1.le, hv.2.trans hu₁_mem.2⟩, abs_le.mp hbw_B⟩
              have huQ : (u₀, b w) ∈ Q := ⟨hu₀_mem, abs_le.mp hbw_B⟩
              have hdist : dist (v, b w) (u₀, b w) < δu := by
                rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
                  abs_of_nonneg (by linarith [hv.1])]
                linarith [hv.2, hu_diff, hhδ, hδ_lt_u]
              simpa [Real.norm_eq_abs, Real.dist_eq] using (hδu _ hvQ _ huQ hdist).le
          rw [hu_diff, abs_of_nonneg hh_pos.le] at hnb
          exact hnb
        have hspace_bound : |Gfun F (u₁, b w + Δ w) - Gfun F (u₁, b w) - Δ w * Gbfun F (u₁, b w) -
            (1 / 2) * (Δ w) ^ 2 * Gbbfun F (u₁, b w)| ≤ (ε / 2) * (Δ w) ^ 2 := by
          have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, (u₁, b w + t * Δ w) ∈ Q := fun t ht => by
            have hseg_B : |b w + t * Δ w| ≤ sb.B := by
              calc |b w + t * Δ w| ≤ |b w| + |t * Δ w| := abs_add_le _ _
                _ = |b w| + t * |Δ w| := by rw [abs_mul, abs_of_nonneg ht.1]
                _ ≤ Real.sqrt R + 1 * sb.r₀ := add_le_add hbw_abs
                    (mul_le_mul ht.2 (hΔ.trans hδ_le_r₀) (abs_nonneg _) zero_le_one)
                _ = sb.B := by rw [sb.hB_eq]; ring
            exact ⟨hu₁_mem, abs_le.mp hseg_B⟩
          have hcd_seg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun z => Gfun F (u₁, z)) (b w + t * Δ w) :=
            fun t ht => (sb.hG_smooth _ (hseg_mem t ht)).comp _ (contDiffAt_const.prodMk contDiffAt_id)
          have htay := taylor_integral_remainder hcd_seg
          change |Gfun F (u₁, b w + Δ w) - Gfun F (u₁, b w) - Δ w * deriv (fun z => Gfun F (u₁, z)) (b w) -
            (1 / 2) * (Δ w) ^ 2 * deriv (deriv (fun z => Gfun F (u₁, z))) (b w)| ≤ _
          rw [htay, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hint_le : |∫ t in (0 : ℝ)..(1 : ℝ),
              (1 - t) * (deriv (deriv (fun z => Gfun F (u₁, z))) (b w + t * Δ w) -
                deriv (deriv (fun z => Gfun F (u₁, z))) (b w))| ≤ ε / 2 := by
            have hcont_t : ContinuousOn (fun t : ℝ =>
                (1 - t) * (deriv (deriv (fun z => Gfun F (u₁, z))) (b w + t * Δ w) -
                  deriv (deriv (fun z => Gfun F (u₁, z))) (b w))) (Icc 0 1) := by
              have h1 : ContinuousOn (fun t : ℝ => Gbbfun F (u₁, b w + t * Δ w)) (Icc 0 1) :=
                sb.hGbb_cont.comp (continuousOn_const.prodMk
                  (continuousOn_const.add (continuousOn_id.mul continuousOn_const))) hseg_mem
              exact (continuousOn_const.sub continuousOn_id).mul (h1.sub continuousOn_const)
            have hhalf : ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * ε = ε / 2 := by
              have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
                (f := fun t : ℝ => (t - t ^ 2 / 2) * ε) (f' := fun t : ℝ => (1 - t) * ε)
                (fun t _ => (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).mul_const ε).congr_deriv (by ring))
                (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable)
              linarith [show ((1 : ℝ) - 1 ^ 2 / 2) * ε - ((0 : ℝ) - 0 ^ 2 / 2) * ε = ε / 2 by ring]
            rw [← Real.norm_eq_abs, ← hhalf]
            refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
            apply intervalIntegral.integral_mono_on (by norm_num)
              (hcont_t.norm.intervalIntegrable_of_Icc (by norm_num))
              (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable)
            intro t ht
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2])]
            apply mul_le_mul_of_nonneg_left _ (by linarith [ht.2])
            have hp1 : (u₁, b w + t * Δ w) ∈ Q := hseg_mem t ht
            have hp2 : (u₁, b w) ∈ Q := ⟨hu₁_mem, abs_le.mp hbw_B⟩
            have hdist : dist (u₁, b w + t * Δ w) (u₁, b w) < δb := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
              have : |b w + t * Δ w - b w| = t * |Δ w| := by
                rw [show b w + t * Δ w - b w = t * Δ w by ring, abs_mul, abs_of_nonneg ht.1]
              rw [this]
              calc t * |Δ w| ≤ 1 * δ := mul_le_mul ht.2 hΔ (abs_nonneg _) zero_le_one
                _ = δ := one_mul δ
                _ < δb := hδ_lt_b
            simpa [Gbbfun, Real.dist_eq] using (hδb _ hp1 _ hp2 hdist).le
          calc (Δ w) ^ 2 * |∫ t in (0 : ℝ)..(1 : ℝ), _| ≤ (Δ w) ^ 2 * (ε / 2) :=
                mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
            _ = (ε / 2) * (Δ w) ^ 2 := by ring
        have hbb_shift : |Gbbfun F (u₁, b w) - Gbbfun F (u₀, b w)| ≤ ε := by
          have hp1 : (u₁, b w) ∈ Q := ⟨hu₁_mem, abs_le.mp hbw_B⟩
          have hp2 : (u₀, b w) ∈ Q := ⟨hu₀_mem, abs_le.mp hbw_B⟩
          have hdist : dist (u₁, b w) (u₀, b w) < δb := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, hu_diff,
              abs_of_nonneg hh_pos.le]
            exact lt_of_le_of_lt hhδ hδ_lt_b
          simpa [Real.dist_eq] using (hδb _ hp1 _ hp2 hdist).le
        dsimp [stepDiff, u₀, u₁, h] at hGcl1 hGcl0 hGLcl0 hGbcl1 hGbbcl0 ⊢
        rw [Set.indicator_of_mem (show Δ w ∈ {y : ℝ | |y| ≤ δ} from hΔ),
          hGcl1, hGcl0, hGLcl0, hGbcl1, hGbbcl0]
        have hdecomp : Gfun F (u₁, b w + Δ w) - Gfun F (u₀, b w) -
            h * (Gufun F (u₀, b w) + 1 / 2 * Gbbfun F (u₀, b w)) -
            Gbfun F (u₁, b w) * Δ w - 1 / 2 * Gbbfun F (u₀, b w) * ((Δ w) ^ 2 - h) =
            (Gfun F (u₁, b w) - Gfun F (u₀, b w) - h * Gufun F (u₀, b w)) +
            (Gfun F (u₁, b w + Δ w) - Gfun F (u₁, b w) - Δ w * Gbfun F (u₁, b w) -
              1 / 2 * (Δ w) ^ 2 * Gbbfun F (u₁, b w)) +
            (1 / 2) * (Δ w) ^ 2 * (Gbbfun F (u₁, b w) - Gbbfun F (u₀, b w)) := by ring
        rw [hdecomp]
        have hU_ge : ε * h + ε * (Δ w) ^ 2 ≤ U w := by
          dsimp [U]
          have h1 : 0 ≤ K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) :=
            mul_nonneg hK0_nn (Set.indicator_apply_nonneg fun _ => zero_le_one)
          have h2 : 0 ≤ (sb.Mbb / 2) * ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w) :=
            mul_nonneg (by have := sb.hMbb0; positivity) (Set.indicator_apply_nonneg fun _ => sq_nonneg _)
          linarith
        refine le_trans ?_ hU_ge
        have h3 : |(1 / 2) * (Δ w) ^ 2 * (Gbbfun F (u₁, b w) - Gbbfun F (u₀, b w))| ≤ (ε / 2) * (Δ w) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc 1 / 2 * (Δ w) ^ 2 * |Gbbfun F (u₁, b w) - Gbbfun F (u₀, b w)|
              ≤ 1 / 2 * (Δ w) ^ 2 * ε := mul_le_mul_of_nonneg_left hbb_shift (by positivity)
            _ = (ε / 2) * (Δ w) ^ 2 := by ring
        have htri1 := abs_add_le
          ((Gfun F (u₁, b w) - Gfun F (u₀, b w) - h * Gufun F (u₀, b w)) +
            (Gfun F (u₁, b w + Δ w) - Gfun F (u₁, b w) - Δ w * Gbfun F (u₁, b w) -
              1 / 2 * (Δ w) ^ 2 * Gbbfun F (u₁, b w)))
          ((1 / 2) * (Δ w) ^ 2 * (Gbbfun F (u₁, b w) - Gbbfun F (u₀, b w)))
        have htri2 := abs_add_le
          (Gfun F (u₁, b w) - Gfun F (u₀, b w) - h * Gufun F (u₀, b w))
          (Gfun F (u₁, b w + Δ w) - Gfun F (u₁, b w) - Δ w * Gbfun F (u₁, b w) -
            1 / 2 * (Δ w) ^ 2 * Gbbfun F (u₁, b w))
        linarith
      · have hΔ_gt : δ < |Δ w| := lt_of_not_ge hΔ
        rw [Set.indicator_of_notMem (show Δ w ∉ {y : ℝ | |y| ≤ δ} from hΔ), mul_zero, sub_zero]
        dsimp [stepDiff, U]
        rw [Set.indicator_of_mem (show Δ w ∈ {y : ℝ | δ < |y|} from hΔ_gt),
          Set.indicator_of_mem (show Δ w ∈ {y : ℝ | δ < |y|} from hΔ_gt), mul_one]
        have h1 : |Gclfun T sb.B F (u₁, w (tgrid s T N (k + 1)))| ≤ sb.MG := by
          simpa [Real.norm_eq_abs] using sb.hGcl_bound (u₁, w (tgrid s T N (k + 1)))
        have h2 : |Gclfun T sb.B F (u₀, b w)| ≤ sb.MG := by
          simpa [Real.norm_eq_abs] using sb.hGcl_bound (u₀, b w)
        have h3 : |GLclfun T sb.B F (u₀, b w)| ≤ sb.ML := by
          simpa [Real.norm_eq_abs] using sb.hGLcl_bound (u₀, b w)
        have h4 : |Gbbclfun T sb.B F (u₀, b w)| ≤ sb.Mbb := by
          simpa [Real.norm_eq_abs] using sb.hGbbcl_bound (u₀, b w)
        have hh_le_L : h ≤ (T : ℝ) - (s : ℝ) := by
          dsimp [h]; rw [hnn_coe hs]
          exact div_le_self hL_pos.le (by linarith)
        have htri : |Gclfun T sb.B F (u₁, w (tgrid s T N (k + 1))) - Gclfun T sb.B F (u₀, b w) -
            h * GLclfun T sb.B F (u₀, b w) - (1 / 2) * Gbbclfun T sb.B F (u₀, b w) * ((Δ w) ^ 2 - h)| ≤
            |Gclfun T sb.B F (u₁, w (tgrid s T N (k + 1)))| + |Gclfun T sb.B F (u₀, b w)| +
            h * |GLclfun T sb.B F (u₀, b w)| +
            (1 / 2) * |Gbbclfun T sb.B F (u₀, b w)| * (Δ w) ^ 2 +
            (1 / 2) * |Gbbclfun T sb.B F (u₀, b w)| * h := by
          have heq : Gclfun T sb.B F (u₁, w (tgrid s T N (k + 1))) - Gclfun T sb.B F (u₀, b w) -
              h * GLclfun T sb.B F (u₀, b w) - (1 / 2) * Gbbclfun T sb.B F (u₀, b w) * ((Δ w) ^ 2 - h) =
              (Gclfun T sb.B F (u₁, w (tgrid s T N (k + 1))) + (-Gclfun T sb.B F (u₀, b w))) +
              ((-h * GLclfun T sb.B F (u₀, b w)) +
                ((-(1 / 2) * Gbbclfun T sb.B F (u₀, b w) * (Δ w) ^ 2) +
                  (1 / 2) * Gbbclfun T sb.B F (u₀, b w) * h)) := by ring
          rw [heq]
          have t1 := abs_add_le
            (Gclfun T sb.B F (u₁, w (tgrid s T N (k + 1))) + (-Gclfun T sb.B F (u₀, b w)))
            ((-h * GLclfun T sb.B F (u₀, b w)) +
              ((-(1 / 2) * Gbbclfun T sb.B F (u₀, b w) * (Δ w) ^ 2) +
                (1 / 2) * Gbbclfun T sb.B F (u₀, b w) * h))
          have t2 := abs_add_le (Gclfun T sb.B F (u₁, w (tgrid s T N (k + 1)))) (-Gclfun T sb.B F (u₀, b w))
          have t3 := abs_add_le (-h * GLclfun T sb.B F (u₀, b w))
            ((-(1 / 2) * Gbbclfun T sb.B F (u₀, b w) * (Δ w) ^ 2) +
              (1 / 2) * Gbbclfun T sb.B F (u₀, b w) * h)
          have t4 := abs_add_le (-(1 / 2) * Gbbclfun T sb.B F (u₀, b w) * (Δ w) ^ 2)
            ((1 / 2) * Gbbclfun T sb.B F (u₀, b w) * h)
          simp only [abs_neg, abs_mul, abs_of_nonneg hh_pos.le,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg (Δ w))] at t2 t3 t4
          linarith
        have hK : |Gclfun T sb.B F (u₁, w (tgrid s T N (k + 1)))| + |Gclfun T sb.B F (u₀, b w)| +
            h * |GLclfun T sb.B F (u₀, b w)| + (1 / 2) * |Gbbclfun T sb.B F (u₀, b w)| * h ≤ K₀ := by
          have hm1 : h * |GLclfun T sb.B F (u₀, b w)| ≤ ((T : ℝ) - (s : ℝ)) * sb.ML :=
            mul_le_mul hh_le_L h3 (abs_nonneg _) hL_pos.le
          have hm2 : |Gbbclfun T sb.B F (u₀, b w)| * h ≤ sb.Mbb * ((T : ℝ) - (s : ℝ)) :=
            mul_le_mul h4 hh_le_L hh_pos.le sb.hMbb0
          have hm3 : 0 ≤ ((T : ℝ) - (s : ℝ)) * sb.Mbb := mul_nonneg hL_pos.le sb.hMbb0
          dsimp [K₀]
          linarith only [h1, h2, hm1, hm2, hm3]
        have hsqb : (1 / 2) * |Gbbclfun T sb.B F (u₀, b w)| * (Δ w) ^ 2 ≤ (sb.Mbb / 2) * (Δ w) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [h4]) (sq_nonneg (Δ w))
        have hpos_eps : 0 ≤ ε * h + ε * (Δ w) ^ 2 := by positivity
        linarith only [htri, hK, hsqb, hpos_eps]
    · simp only [Set.indicator_of_notMem hw, f1, f2, zero_mul, sub_self, abs_zero]
      dsimp [U]
      have h1 : 0 ≤ K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) :=
        mul_nonneg hK0_nn (Set.indicator_apply_nonneg fun _ => zero_le_one)
      have h2 : 0 ≤ (sb.Mbb / 2) * ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w) :=
        mul_nonneg (by have := sb.hMbb0; positivity) (Set.indicator_apply_nonneg fun _ => sq_nonneg _)
      have h3 : 0 ≤ ε * h + ε * (Δ w) ^ 2 := by positivity
      linarith
  have hi1 : Integrable (fun w => ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w)) W :=
    integrable_comp_hasLaw hlawΔ
      ((integrable_const 1).indicator (measurableSet_lt measurable_const measurable_abs))
  have hi2 : Integrable (fun w => ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w)) W :=
    integrable_comp_hasLaw hlawΔ
      ((memLp_id_gaussianReal 2).integrable_sq.indicator (measurableSet_lt measurable_const measurable_abs))
  have hU_int : Integrable U W :=
    (((integrable_const (ε * h)).add (hΔ2_int.const_mul ε)).add (hi1.const_mul K₀)).add
      (hi2.const_mul (sb.Mbb / 2))
  rw [heq_sub]
  calc |∫ w, (E.indicator (stepDiff T sb.B F s N k) w - f1 w * g1 (Δ w) - f2 w * g2 (Δ w)) ∂W|
      ≤ ∫ w, |E.indicator (stepDiff T sb.B F s N k) w - f1 w * g1 (Δ w) - f2 w * g2 (Δ w)| ∂W :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, U w ∂W :=
        integral_mono ((hint_step.sub hint_m1).sub hint_m2).abs hU_int hpt_bound
    _ ≤ 2 * ε * h + (K₀ * C4 / δ ^ 4 + (sb.Mbb / 2) * C4 / δ ^ 2) * h ^ 2 := by
        have hU1 : ∫ w, U w ∂W =
            (∫ w, (ε * h + ε * (Δ w) ^ 2 + K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w)) ∂W) +
            ∫ w, (sb.Mbb / 2) * ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w) ∂W :=
          integral_add (((integrable_const (ε * h)).add (hΔ2_int.const_mul ε)).add (hi1.const_mul K₀))
            (hi2.const_mul (sb.Mbb / 2))
        have hU2 : ∫ w, (ε * h + ε * (Δ w) ^ 2 + K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w)) ∂W =
            (∫ w, (ε * h + ε * (Δ w) ^ 2) ∂W) +
            ∫ w, K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) ∂W :=
          integral_add ((integrable_const (ε * h)).add (hΔ2_int.const_mul ε)) (hi1.const_mul K₀)
        have hU3 : ∫ w, (ε * h + ε * (Δ w) ^ 2) ∂W =
            (∫ _w, (ε * h) ∂W) + ∫ w, ε * (Δ w) ^ 2 ∂W :=
          integral_add (integrable_const (ε * h)) (hΔ2_int.const_mul ε)
        rw [hU1, hU2, hU3, integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul, integral_const_mul]
        have hIΔ2 : ∫ w, (Δ w) ^ 2 ∂W = h := by
          rw [integral_comp_hasLaw hlawΔ (g := fun x : ℝ => x ^ 2) (continuous_pow 2).aestronglyMeasurable]
          exact integral_sq_gaussianReal (hnn s T N)
        have hI1 : ∫ w, ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) ∂W ≤ C4 * h ^ 2 / δ ^ 4 := by
          rw [integral_comp_hasLaw hlawΔ (g := ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)))
            ((measurable_const.indicator (measurableSet_lt measurable_const measurable_abs)).aestronglyMeasurable)]
          exact integral_indicator_abs_gt_one_le (hnn s T N) hδ_pos
        have hI2 : ∫ w, ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w) ∂W ≤ C4 * h ^ 2 / δ ^ 2 := by
          rw [integral_comp_hasLaw hlawΔ (g := ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2))
            (((measurable_id.pow_const 2).indicator (measurableSet_lt measurable_const measurable_abs)).aestronglyMeasurable)]
          exact integral_indicator_abs_gt_sq_le (hnn s T N) hδ_pos
        rw [hIΔ2]
        have hM1 := mul_le_mul_of_nonneg_left hI1 hK0_nn
        have hM2 := mul_le_mul_of_nonneg_left hI2 (by have := sb.hMbb0; positivity : (0 : ℝ) ≤ sb.Mbb / 2)
        have hring : K₀ * (C4 * h ^ 2 / δ ^ 4) + (sb.Mbb / 2) * (C4 * h ^ 2 / δ ^ 2) =
            (K₀ * C4 / δ ^ 4 + (sb.Mbb / 2) * C4 / δ ^ 2) * h ^ 2 := by ring
        linarith only [hM1, hM2, hring]

private lemma tendsto_SN_aux {W : Measure Paths} (hW : wiener W)
    {T s : ℝ≥0} (hs_lt : s < T) {R : ℝ} {F : ℝ × ℝ → ℝ} (sb : SmoothBox T R F)
    {A' : Set Paths} (hA'_borel : MeasurableSet A') :
    Tendsto (fun N : ℕ => ∫ w,
        (∑ k ∈ Finset.range (N + 1),
          (A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}).indicator
            (stepDiff T sb.B F s N k) w) ∂W)
      atTop (𝓝 (∫ w in A',
        ((Gclfun T sb.B F ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w))) -
          Gclfun T sb.B F ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w)))) -
        ∫ u in (halt s R (squarePath w) : ℝ)..(halt T R (squarePath w) : ℝ),
          GLclfun T sb.B F (u, w u.toNNReal)) ∂W)) := by
  have : IsProbabilityMeasure W := hW.isGaussianProcess.isProbabilityMeasure
  have hs : s ≤ T := hs_lt.le
  have hL_pos : (0 : ℝ) < (T : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs_lt)
  let E : ℕ → ℕ → Set Paths := fun N k => A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}
  let SN : ℕ → Paths → ℝ := fun N w =>
    ∑ k ∈ Finset.range (N + 1), (E N k).indicator (stepDiff T sb.B F s N k) w
  let D : Paths → ℝ := fun w =>
    (Gclfun T sb.B F ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w))) -
      Gclfun T sb.B F ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w)))) -
    ∫ u in (halt s R (squarePath w) : ℝ)..(halt T R (squarePath w) : ℝ),
      GLclfun T sb.B F (u, w u.toNNReal)
  have hE_borel : ∀ N k, MeasurableSet (E N k) := fun N k =>
    hA'_borel.inter ((past_le_borel _ _ (measurableSet_lt_halt_past T (tgrid s T N k) R)).preimage measurable_squarePath)
  have hfilt_eq : ∀ (N : ℕ) (τ : ℝ≥0),
      (Finset.range (N + 1)).filter (fun k : ℕ => tgrid s T N k < τ) =
        Finset.range ((Finset.range (N + 1)).filter (fun k : ℕ => tgrid s T N k < τ)).card := by
    intro N τ
    refine filter_range_eq_range_card (N + 1) (fun k : ℕ => tgrid s T N k < τ) fun k₁ k₂ hlt hk2 => ?_
    have hle : tgrid s T N k₁ ≤ tgrid s T N k₂ := by
      unfold tgrid
      have hk12 : (k₁ : ℝ≥0) ≤ (k₂ : ℝ≥0) := by exact_mod_cast hlt.le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk12 zero_le)
    exact lt_of_le_of_lt hle hk2
  rw [← integral_indicator hA'_borel]
  apply tendsto_integral_of_dominated_convergence (fun _ => 2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML)
  · intro N
    have hmeas_SN : Measurable (SN N) := by
      apply Finset.measurable_sum
      intro k _
      have hm : Measurable (stepDiff T sb.B F s N k) := by
        unfold stepDiff
        exact ((sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)).sub
          (sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable))).sub
          (measurable_const.mul (sb.hGLcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)))
      exact hm.indicator (hE_borel N k)
    exact hmeas_SN.aestronglyMeasurable
  · exact integrable_const _
  · intro N
    filter_upwards with w
    change ‖SN N w‖ ≤ 2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML
    by_cases hwA : w ∈ A'
    · let τ := halt T R (squarePath w)
      let m := ((Finset.range (N + 1)).filter (fun k : ℕ => tgrid s T N k < τ)).card
      have hfilt := hfilt_eq N τ
      have hSN_eq : SN N w =
          (Gclfun T sb.B F ((tgrid s T N m : ℝ), w (tgrid s T N m)) -
            Gclfun T sb.B F ((tgrid s T N 0 : ℝ), w (tgrid s T N 0))) -
          ∑ k ∈ Finset.range m, (hnn s T N : ℝ) * GLclfun T sb.B F ((tgrid s T N k : ℝ), w (tgrid s T N k)) := by
        have h1 : SN N w = ∑ k ∈ Finset.range m, stepDiff T sb.B F s N k w := by
          dsimp [SN]
          have hmem : ∀ k ∈ Finset.range (N + 1),
              (E N k).indicator (stepDiff T sb.B F s N k) w = if tgrid s T N k < τ then stepDiff T sb.B F s N k w else 0 := by
            intro k _
            by_cases hlt : tgrid s T N k < τ
            · rw [Set.indicator_of_mem (show w ∈ E N k from ⟨hwA, hlt⟩), if_pos hlt]
            · rw [Set.indicator_of_notMem (fun h => hlt h.2), if_neg hlt]
          rw [Finset.sum_congr rfl hmem, ← Finset.sum_filter, hfilt]
        rw [h1]
        dsimp [stepDiff]
        rw [Finset.sum_sub_distrib,
          Finset.sum_range_sub (fun k => Gclfun T sb.B F ((tgrid s T N k : ℝ), w (tgrid s T N k)))]
      rw [hSN_eq]
      have hm_le : m ≤ N + 1 := by
        have : Finset.range m ⊆ Finset.range (N + 1) := by rw [← hfilt]; exact Finset.filter_subset _ _
        simpa using Finset.card_le_card this
      have hnorm1 : ‖Gclfun T sb.B F ((tgrid s T N m : ℝ), w (tgrid s T N m)) -
          Gclfun T sb.B F ((tgrid s T N 0 : ℝ), w (tgrid s T N 0))‖ ≤ 2 * sb.MG := by
        calc _ ≤ ‖Gclfun T sb.B F ((tgrid s T N m : ℝ), w (tgrid s T N m))‖ +
              ‖Gclfun T sb.B F ((tgrid s T N 0 : ℝ), w (tgrid s T N 0))‖ := norm_sub_le _ _
          _ ≤ sb.MG + sb.MG := add_le_add (sb.hGcl_bound _) (sb.hGcl_bound _)
          _ = 2 * sb.MG := by ring
      have hnorm2 : ‖∑ k ∈ Finset.range m, (hnn s T N : ℝ) * GLclfun T sb.B F ((tgrid s T N k : ℝ), w (tgrid s T N k))‖ ≤
          ((T : ℝ) - (s : ℝ)) * sb.ML := by
        calc _ ≤ ∑ k ∈ Finset.range m, ‖(hnn s T N : ℝ) * GLclfun T sb.B F ((tgrid s T N k : ℝ), w (tgrid s T N k))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range m, (hnn s T N : ℝ) * sb.ML := by
              apply Finset.sum_le_sum
              intro k _
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hnn s T N).coe_nonneg]
              exact mul_le_mul_of_nonneg_left (sb.hGLcl_bound _) (hnn s T N).coe_nonneg
          _ = (m : ℝ) * ((hnn s T N : ℝ) * sb.ML) := by simp
          _ ≤ ((N : ℝ) + 1) * ((hnn s T N : ℝ) * sb.ML) := by
              have hmr : (m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hm_le
              exact mul_le_mul_of_nonneg_right hmr (mul_nonneg (hnn s T N).coe_nonneg sb.hML0)
          _ = ((T : ℝ) - (s : ℝ)) * sb.ML := by rw [hnn_coe hs]; field_simp
      exact (norm_sub_le _ _).trans (add_le_add hnorm1 hnorm2)
    · have h0 : SN N w = 0 := Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun h => hwA h.1) _
      rw [h0, norm_zero]
      have := sb.hMG0; have := sb.hML0; positivity
  · filter_upwards with w
    change Tendsto (fun N => SN N w) atTop (𝓝 (A'.indicator D w))
    by_cases hwA : w ∈ A'
    · rw [Set.indicator_of_mem hwA]
      let τ := halt T R (squarePath w)
      have hτs : halt s R (squarePath w) = min s τ := halt_min_eq hs
      by_cases hτ_le : τ ≤ s
      · have hSN0 : ∀ N, SN N w = 0 := fun N => Finset.sum_eq_zero fun k _ => by
          apply Set.indicator_of_notMem
          intro h
          have hsk : s ≤ tgrid s T N k := le_self_add
          exact not_lt_of_ge (hτ_le.trans hsk) h.2
        have hD0 : D w = 0 := by
          dsimp [D]
          rw [hτs, min_eq_right hτ_le, sub_self, intervalIntegral.integral_same, sub_zero]
        simp_rw [hSN0, hD0]
        exact tendsto_const_nhds
      · have hs_lt_τ : s < τ := lt_of_not_ge hτ_le
        have hτ_le_T : τ ≤ T := halt_le T R (squarePath w)
        have hD_eq : D w =
            (Gclfun T sb.B F ((τ : ℝ), w τ) - Gclfun T sb.B F ((s : ℝ), w s)) -
            ∫ u in (s : ℝ)..(τ : ℝ), GLclfun T sb.B F (u, w u.toNNReal) := by
          dsimp [D]; rw [hτs, min_eq_left hs_lt_τ.le]
        rw [hD_eq]
        let mN : ℕ → ℕ := fun N => ((Finset.range (N + 1)).filter (fun k : ℕ => tgrid s T N k < τ)).card
        have hSN_split : ∀ N, SN N w =
            (Gclfun T sb.B F ((tgrid s T N (mN N) : ℝ), w (tgrid s T N (mN N))) -
              Gclfun T sb.B F ((s : ℝ), w s)) -
            ∑ k ∈ Finset.range (N + 1),
              if (s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)) < (τ : ℝ)
              then (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)) *
                GLclfun T sb.B F ((s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)),
                  w ((s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1))).toNNReal)
              else 0 := by
          intro N
          have hfilt := hfilt_eq N τ
          have h1 : SN N w = ∑ k ∈ Finset.range (mN N), stepDiff T sb.B F s N k w := by
            dsimp [SN]
            have hmem : ∀ k ∈ Finset.range (N + 1),
                (E N k).indicator (stepDiff T sb.B F s N k) w = if tgrid s T N k < τ then stepDiff T sb.B F s N k w else 0 := by
              intro k _
              by_cases hlt : tgrid s T N k < τ
              · rw [Set.indicator_of_mem (show w ∈ E N k from ⟨hwA, hlt⟩), if_pos hlt]
              · rw [Set.indicator_of_notMem (fun h => hlt h.2), if_neg hlt]
            rw [Finset.sum_congr rfl hmem, ← Finset.sum_filter, hfilt]
          rw [h1]
          dsimp [stepDiff]
          rw [Finset.sum_sub_distrib,
            Finset.sum_range_sub (fun k => Gclfun T sb.B F ((tgrid s T N k : ℝ), w (tgrid s T N k)))]
          have ht0 : tgrid s T N 0 = s := by simp [tgrid]
          rw [ht0]
          congr 1
          rw [← hfilt, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          have hcoe_tk : (tgrid s T N k : ℝ) = (s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)) := by
            unfold tgrid
            rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hnn_coe hs]
          have hlt_iff : tgrid s T N k < τ ↔ (s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)) < (τ : ℝ) := by
            rw [← hcoe_tk]; exact_mod_cast Iff.rfl
          by_cases hlt : tgrid s T N k < τ
          · rw [if_pos hlt, if_pos (hlt_iff.mp hlt), hnn_coe hs, ← hcoe_tk, Real.toNNReal_coe]
          · rw [if_neg hlt, if_neg (mt hlt_iff.mpr hlt)]
        simp_rw [hSN_split]
        have hlim_tau : Tendsto (fun N => tgrid s T N (mN N)) atTop (𝓝 τ) := by
          rw [← NNReal.tendsto_coe, tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (g := fun N : ℕ => (hnn s T N : ℝ)) (fun _ => norm_nonneg _) (fun N => ?_) ?_
          · have hfilt := hfilt_eq N τ
            have hm_pos : 0 < mN N := by
              have h0 : 0 ∈ Finset.range (mN N) := by
                rw [← hfilt, Finset.mem_filter, Finset.mem_range]
                exact ⟨Nat.succ_pos N, by simpa [tgrid] using hs_lt_τ⟩
              exact Finset.mem_range.mp h0
            have hm_le : mN N ≤ N + 1 := by
              have : Finset.range (mN N) ⊆ Finset.range (N + 1) := by rw [← hfilt]; exact Finset.filter_subset _ _
              simpa using Finset.card_le_card this
            have hlo : tgrid s T N (mN N - 1) < τ := by
              have hmem : mN N - 1 ∈ Finset.range (mN N) := Finset.mem_range.mpr (by omega)
              rw [← hfilt, Finset.mem_filter] at hmem
              exact hmem.2
            have hhi : τ ≤ tgrid s T N (mN N) := by
              by_cases hfull : mN N = N + 1
              · rw [hfull, tgrid_top hs N]; exact hτ_le_T
              · have hnot : mN N ∉ Finset.range (mN N) := by simp
                rw [← hfilt, Finset.mem_filter, Finset.mem_range] at hnot
                push Not at hnot
                exact hnot (by omega)
            have hstep : (tgrid s T N (mN N) : ℝ) - (tgrid s T N (mN N - 1) : ℝ) = (hnn s T N : ℝ) := by
              set k := mN N - 1
              have hm1 : mN N = k + 1 := by omega
              rw [hm1, tgrid_succ s T N k, NNReal.coe_add]; ring
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hhi))]
            have hlo' : (tgrid s T N (mN N - 1) : ℝ) < (τ : ℝ) := by exact_mod_cast hlo
            linarith
          · simp_rw [hnn_coe hs]
            have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa [div_eq_mul_inv] using h1.const_mul ((T : ℝ) - (s : ℝ))
        have hlim1 : Tendsto (fun N => Gclfun T sb.B F ((tgrid s T N (mN N) : ℝ), w (tgrid s T N (mN N))) -
            Gclfun T sb.B F ((s : ℝ), w s))
            atTop (𝓝 (Gclfun T sb.B F ((τ : ℝ), w τ) - Gclfun T sb.B F ((s : ℝ), w s))) := by
          have hc : Continuous (fun u : ℝ≥0 => Gclfun T sb.B F ((u : ℝ), w u)) :=
            sb.hGcl_cont.comp (NNReal.continuous_coe.prodMk w.continuous)
          exact (hc.continuousAt.tendsto.comp hlim_tau).sub tendsto_const_nhds
        have hlim2 := tendsto_truncated_riemann_sum
          (f := fun u : ℝ => GLclfun T sb.B F (u, w u.toNNReal))
          (sb.hGLcl_cont.comp (continuous_id.prodMk (w.continuous.comp continuous_real_toNNReal)))
          (by exact_mod_cast hs_lt_τ.le) (by exact_mod_cast hτ_le_T) (by exact_mod_cast hs_lt)
        exact hlim1.sub hlim2
    · rw [Set.indicator_of_notMem hwA]
      have h0 : ∀ N, SN N w = 0 := fun N => Finset.sum_eq_zero fun k _ =>
        Set.indicator_of_notMem (fun h => hwA h.1) _
      simp_rw [h0]
      exact tendsto_const_nhds

-- ### 7. Main theorem: `solves (W.map squarePath) 0 squareCoef`

private lemma terminal_squarePath_eq {T r : ℝ≥0} (hr : r ≤ T) {R : ℝ} (hR : 0 < R)
    {F : ℝ × ℝ → ℝ} (sb : SmoothBox T R F) {w : Paths} (hw0 : w 0 = 0) :
    terminal r R F (squarePath w) =
      Gclfun T sb.B F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w))) := by
  have hy0 : squarePath w 0 < R := by change w 0 * w 0 < R; rw [hw0, mul_zero]; exact hR
  have htau_le : (halt r R (squarePath w) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (halt_le r R (squarePath w)).trans hr
  have hw_le : (w (halt r R (squarePath w))) ^ 2 ≤ R := by
    simpa [sq, squarePath] using le_R_of_le_halt hy0 (le_refl (halt r R (squarePath w)))
  have habs_le : |w (halt r R (squarePath w))| ≤ sb.B := by
    have h1 : |w (halt r R (squarePath w))| ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hw_le
    rw [sb.hB_eq]; linarith [sb.hr₀_pos]
  simp only [terminal, Gclfun, Gfun, clampT_eq (halt r R (squarePath w)).coe_nonneg htau_le,
    clampB_eq habs_le]
  change F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w)) * w (halt r R (squarePath w))) = _
  rw [sq]

private lemma accumulated_squarePath_eq {T r : ℝ≥0} (hr : r ≤ T) {R : ℝ} (hR : 0 < R)
    {F : ℝ × ℝ → ℝ} (sb : SmoothBox T R F) {w : Paths} (hw0 : w 0 = 0) :
    accumulated squareCoef F r R (squarePath w) =
      ∫ u in (0 : ℝ)..(halt r R (squarePath w) : ℝ), GLclfun T sb.B F (u, w u.toNNReal) := by
  have hy0 : squarePath w 0 < R := by change w 0 * w 0 < R; rw [hw0, mul_zero]; exact hR
  have htau_le : (halt r R (squarePath w) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (halt_le r R (squarePath w)).trans hr
  unfold accumulated
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (halt r R (squarePath w)).coe_nonneg] at hu
  have hu_le : u.toNNReal ≤ halt r R (squarePath w) := by rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
  have hw_le : (w u.toNNReal) ^ 2 ≤ R := by
    simpa [sq, squarePath] using le_R_of_le_halt hy0 hu_le
  have habs_le : |w u.toNNReal| ≤ sb.B := by
    have h1 : |w u.toNNReal| ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hw_le
    rw [sb.hB_eq]; linarith [sb.hr₀_pos]
  have huT : u ≤ (T : ℝ) := hu.2.trans htau_le
  simp only [GLclfun, clampT_eq hu.1 huT, clampB_eq habs_le]
  rw [sb.hGgen_eq (u, w u.toNNReal) ⟨⟨hu.1, huT⟩, abs_le.mp habs_le⟩]
  change generator squareCoef F u (w u.toNNReal * w u.toNNReal) = _
  rw [sq]

private lemma solves_squarePath {W : Measure Paths} (hW : wiener W) :
    solves (W.map squarePath) 0 squareCoef := by
  have : IsProbabilityMeasure W := hW.isGaussianProcess.isProbabilityMeasure
  have hprob_sq : IsProbabilityMeasure (W.map squarePath) :=
    Measure.isProbabilityMeasure_map measurable_squarePath.aemeasurable
  have hgood_map : ∀ᵐ y ∂(W.map squarePath), y 0 = 0 ∧ ∀ s : ℝ≥0, 0 ≤ y s := by
    have h0 : ∀ᵐ w ∂W, w 0 = 0 := hW.eval_zero_ae_eq_zero
    rw [ae_map_iff measurable_squarePath.aemeasurable]
    · filter_upwards [h0] with w hw
      refine ⟨?_, fun s => ?_⟩
      · change w 0 * w 0 = 0; rw [hw, mul_zero]
      · change 0 ≤ w s * w s; exact mul_self_nonneg (w s)
    · have h1 : MeasurableSet {y : Paths | y 0 = 0} :=
        measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const
      obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
      have h2_eq : {y : Paths | ∀ s : ℝ≥0, 0 ≤ y s} = ⋂ s ∈ D, {y : Paths | 0 ≤ y s} := by
        ext y
        simp only [mem_ofPred_eq, mem_iInter]
        constructor
        · intro h s _; exact h s
        · intro h s
          have hclosed : IsClosed {t : ℝ≥0 | 0 ≤ y t} := isClosed_le continuous_const y.continuous
          have hcl : closure D ⊆ {t : ℝ≥0 | 0 ≤ y t} := closure_minimal (fun t ht => h t ht) hclosed
          exact hcl (by rw [hD_dense.closure_eq]; trivial)
      have h2 : MeasurableSet {y : Paths | ∀ s : ℝ≥0, 0 ≤ y s} := by
        rw [h2_eq]
        exact MeasurableSet.biInter hD_cnt fun s _ =>
          measurableSet_le measurable_const (continuous_eval_const s).measurable
      exact h1.inter h2
  refine ⟨hprob_sq, hgood_map, ?_⟩
  intro T R _ hR F hF
  obtain ⟨sb⟩ := exists_smooth_box T hR F hF
  have hterm_map_int : ∀ s : ℝ≥0, s ≤ T → Integrable (terminal s R F) (W.map squarePath) := by
    intro s hs
    have hmeas_y : Measurable (fun y : Paths => Gclfun T sb.B F ((halt s R y : ℝ), Real.sqrt (max 0 (y (halt s R y))))) := by
      have ht := measurable_halt s R
      have hev := continuous_eval.measurable.comp (measurable_id.prodMk ht)
      exact sb.hGcl_cont.measurable.comp ((NNReal.continuous_coe.measurable.comp ht).prodMk
        (Real.continuous_sqrt.measurable.comp (measurable_const.max hev)))
    have hae : (fun y : Paths => Gclfun T sb.B F ((halt s R y : ℝ), Real.sqrt (max 0 (y (halt s R y))))) =ᵐ[W.map squarePath]
        terminal s R F := by
      filter_upwards [hgood_map] with y ⟨hy0, hynonneg⟩
      have h0lt : y 0 < R := by rw [hy0]; exact hR
      have htau_le : (halt s R y : ℝ) ≤ (T : ℝ) := by exact_mod_cast (halt_le s R y).trans hs
      have hy_le : y (halt s R y) ≤ R := le_R_of_le_halt h0lt le_rfl
      have hy_nn : 0 ≤ y (halt s R y) := hynonneg _
      have hsqrt_le : |Real.sqrt (max 0 (y (halt s R y)))| ≤ sb.B := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), max_eq_right hy_nn]
        have : Real.sqrt (y (halt s R y)) ≤ Real.sqrt R := Real.sqrt_le_sqrt hy_le
        rw [sb.hB_eq]; linarith [sb.hr₀_pos]
      dsimp only [Gclfun, Gfun, terminal]
      rw [clampT_eq (halt s R y).coe_nonneg htau_le, clampB_eq hsqrt_le,
        max_eq_right hy_nn, Real.sq_sqrt hy_nn]
    exact (Integrable.of_bound hmeas_y.aestronglyMeasurable sb.MG (ae_of_all _ fun y => sb.hGcl_bound _)).congr hae
  have hacc_map_int : ∀ s : ℝ≥0, s ≤ T → Integrable (accumulated squareCoef F s R) (W.map squarePath) := by
    intro s hs
    let g_y : Paths → ℝ := fun y =>
      ∫ u in (0 : ℝ)..(halt s R y : ℝ), GLclfun T sb.B F (u, Real.sqrt (max 0 (y u.toNNReal)))
    have hmeas_y : Measurable g_y := by
      have ht := measurable_halt s R
      let rsum : ℕ → Paths → ℝ := fun N y =>
        let τ := (halt s R y : ℝ)
        let h := τ / ((N : ℝ) + 1)
        ∑ k ∈ Finset.range (N + 1), h * GLclfun T sb.B F ((k : ℝ) * h, Real.sqrt (max 0 (y ((k : ℝ) * h).toNNReal)))
      have hrsum_meas : ∀ N, Measurable (rsum N) := by
        intro N
        apply Finset.measurable_sum
        intro k _
        have hτ : Measurable (fun y : Paths => (halt s R y : ℝ)) := NNReal.continuous_coe.measurable.comp ht
        have hh := hτ.div_const ((N : ℝ) + 1)
        have harg : Measurable (fun y : Paths => (k : ℝ) * ((halt s R y : ℝ) / ((N : ℝ) + 1))) :=
          measurable_const.mul hh
        have harg_nn := continuous_real_toNNReal.measurable.comp harg
        have hev := continuous_eval.measurable.comp (measurable_id.prodMk harg_nn)
        exact hh.mul (sb.hGLcl_cont.measurable.comp
          (harg.prodMk (Real.continuous_sqrt.measurable.comp (measurable_const.max hev))))
      refine measurable_of_tendsto_metrizable hrsum_meas (tendsto_pi_nhds.mpr fun y => ?_)
      have hf : Continuous (fun u : ℝ => GLclfun T sb.B F (u, Real.sqrt (max 0 (y u.toNNReal)))) :=
        sb.hGLcl_cont.comp (continuous_id.prodMk
          (Real.continuous_sqrt.comp (continuous_const.max (y.continuous.comp continuous_real_toNNReal))))
      simpa [rsum, g_y] using tendsto_left_riemann_sum hf (halt s R y).coe_nonneg
    have hae : g_y =ᵐ[W.map squarePath] accumulated squareCoef F s R := by
      filter_upwards [hgood_map] with y ⟨hy0, hynonneg⟩
      have h0lt : y 0 < R := by rw [hy0]; exact hR
      have htau_le : (halt s R y : ℝ) ≤ (T : ℝ) := by exact_mod_cast (halt_le s R y).trans hs
      dsimp [g_y, accumulated]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (halt s R y).coe_nonneg] at hu
      have hu_le : u.toNNReal ≤ halt s R y := by rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
      have hy_le : y u.toNNReal ≤ R := le_R_of_le_halt h0lt hu_le
      have hy_nn : 0 ≤ y u.toNNReal := hynonneg _
      have huT : u ≤ (T : ℝ) := hu.2.trans htau_le
      have hsqrt_le : |Real.sqrt (max 0 (y u.toNNReal))| ≤ sb.B := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), max_eq_right hy_nn]
        have : Real.sqrt (y u.toNNReal) ≤ Real.sqrt R := Real.sqrt_le_sqrt hy_le
        rw [sb.hB_eq]; linarith [sb.hr₀_pos]
      simp only [GLclfun, clampT_eq hu.1 huT, clampB_eq hsqrt_le]
      rw [sb.hGgen_eq (u, Real.sqrt (max 0 (y u.toNNReal))) ⟨⟨hu.1, huT⟩, abs_le.mp hsqrt_le⟩,
        max_eq_right hy_nn, Real.sq_sqrt hy_nn]
    have hbound : ∀ y : Paths, ‖g_y y‖ ≤ sb.ML * (T : ℝ) := by
      intro y
      have htau_le : (halt s R y : ℝ) ≤ (T : ℝ) := by exact_mod_cast (halt_le s R y).trans hs
      calc ‖g_y y‖ ≤ sb.ML * |(halt s R y : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => sb.hGLcl_bound _
        _ = sb.ML * (halt s R y : ℝ) := by rw [sub_zero, abs_of_nonneg (halt s R y).coe_nonneg]
        _ ≤ sb.ML * (T : ℝ) := mul_le_mul_of_nonneg_left htau_le sb.hML0
    exact (Integrable.of_bound hmeas_y.aestronglyMeasurable (sb.ML * (T : ℝ)) (ae_of_all _ hbound)).congr hae
  refine ⟨hterm_map_int T le_rfl, hacc_map_int T le_rfl, ?_⟩
  intro s hs A hA
  by_cases hsT : s = T
  · subst hsT; rfl
  have hs_lt : s < T := lt_of_le_of_ne hs hsT
  have hL_pos : (0 : ℝ) < (T : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs_lt)
  have hA_borel : MeasurableSet A := past_le_borel s A hA
  have hpull : ∀ r : ℝ≥0, r ≤ T →
      (∫ y in A, terminal r R F y - accumulated squareCoef F r R y ∂W.map squarePath) =
      ∫ w in squarePath ⁻¹' A,
        (Gclfun T sb.B F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt r R (squarePath w) : ℝ), GLclfun T sb.B F (u, w u.toNNReal)) ∂W := by
    intro r hr
    have hint_sub : Integrable (fun y => terminal r R F y - accumulated squareCoef F r R y)
        (W.map squarePath) := (hterm_map_int r hr).sub (hacc_map_int r hr)
    rw [setIntegral_map hA_borel hint_sub.aestronglyMeasurable measurable_squarePath.aemeasurable]
    apply setIntegral_congr_ae (hA_borel.preimage measurable_squarePath)
    filter_upwards [hW.eval_zero_ae_eq_zero] with w hw0 _
    rw [terminal_squarePath_eq hr hR sb hw0, accumulated_squarePath_eq hr hR sb hw0]
  rw [hpull T le_rfl, hpull s hs]
  let A' : Set Paths := squarePath ⁻¹' A ∩ {w : Paths | w 0 = 0}
  have hA'_past : @MeasurableSet Paths (past s) A' :=
    (hA.preimage (measurable_squarePath_past s)).inter
      (measurableSet_eq_fun (measurable_eval_past zero_le) measurable_const)
  have hA'_borel : MeasurableSet A' := past_le_borel s A' hA'_past
  let D : Paths → ℝ := fun w =>
    (Gclfun T sb.B F ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w))) -
      Gclfun T sb.B F ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w)))) -
    ∫ u in (halt s R (squarePath w) : ℝ)..(halt T R (squarePath w) : ℝ),
      GLclfun T sb.B F (u, w u.toNNReal)
  have hgoal_eq : (∫ w in squarePath ⁻¹' A,
        (Gclfun T sb.B F ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt T R (squarePath w) : ℝ), GLclfun T sb.B F (u, w u.toNNReal)) ∂W) -
      (∫ w in squarePath ⁻¹' A,
        (Gclfun T sb.B F ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt s R (squarePath w) : ℝ), GLclfun T sb.B F (u, w u.toNNReal)) ∂W) =
      ∫ w in A', D w ∂W := by
    have hint_r : ∀ r : ℝ≥0, r ≤ T → IntegrableOn (fun w : Paths =>
        Gclfun T sb.B F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt r R (squarePath w) : ℝ), GLclfun T sb.B F (u, w u.toNNReal))
        (squarePath ⁻¹' A) W := by
      intro r hr
      have h1 : Integrable (fun w : Paths => terminal r R F (squarePath w) -
          accumulated squareCoef F r R (squarePath w)) W :=
        ((hterm_map_int r hr).sub (hacc_map_int r hr)).comp_measurable measurable_squarePath
      have hae : (fun w : Paths => terminal r R F (squarePath w) -
            accumulated squareCoef F r R (squarePath w)) =ᵐ[W]
          (fun w : Paths =>
            Gclfun T sb.B F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w))) -
              ∫ u in (0 : ℝ)..(halt r R (squarePath w) : ℝ), GLclfun T sb.B F (u, w u.toNNReal)) := by
        filter_upwards [hW.eval_zero_ae_eq_zero] with w hw0
        rw [terminal_squarePath_eq hr hR sb hw0, accumulated_squarePath_eq hr hR sb hw0]
      exact (h1.congr hae).integrableOn
    rw [← integral_sub (hint_r T le_rfl) (hint_r s hs)]
    have hset_eq : (squarePath ⁻¹' A : Set Paths) =ᵐ[W] A' := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with w hw0
      change (w ∈ squarePath ⁻¹' A) = (w ∈ squarePath ⁻¹' A ∧ w 0 = 0)
      simp [hw0]
    rw [setIntegral_congr_set hset_eq]
    apply setIntegral_congr_fun hA'_borel
    intro w _
    have hcont_w : Continuous (fun u : ℝ => GLclfun T sb.B F (u, w u.toNNReal)) :=
      sb.hGLcl_cont.comp (continuous_id.prodMk (w.continuous.comp continuous_real_toNNReal))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := (halt s R (squarePath w) : ℝ)) (c := (halt T R (squarePath w) : ℝ))
      (hcont_w.intervalIntegrable _ _) (hcont_w.intervalIntegrable _ _)
    dsimp [D]
    linarith
  suffices hzero : ∫ w in A', D w ∂W = 0 by linarith
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε' hε' => ?_) (abs_nonneg _))
  rw [zero_add]
  let ε : ℝ := ε' / (2 * ((T : ℝ) - (s : ℝ)))
  have hε : 0 < ε := div_pos hε' (by positivity)
  have hQ_comp : IsCompact (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B) := isCompact_Icc.prod isCompact_Icc
  have hGu_uc := hQ_comp.uniformContinuousOn_of_continuous sb.hGu_cont
  have hGbb_uc := hQ_comp.uniformContinuousOn_of_continuous sb.hGbb_cont
  rw [Metric.uniformContinuousOn_iff] at hGu_uc hGbb_uc
  obtain ⟨δu, hδu_pos, hδu⟩ := hGu_uc ε hε
  obtain ⟨δb, hδb_pos, hδb⟩ := hGbb_uc ε hε
  let δ : ℝ := min sb.r₀ (min (δu / 2) (δb / 2))
  have hδ_pos : 0 < δ := lt_min sb.hr₀_pos (lt_min (half_pos hδu_pos) (half_pos hδb_pos))
  have hδ_le_r₀ : δ ≤ sb.r₀ := min_le_left _ _
  have hδ_lt_u : δ < δu := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδu_pos)
  have hδ_lt_b : δ < δb := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδb_pos)
  let Cδ : ℝ := (2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML + ((T : ℝ) - (s : ℝ)) * sb.Mbb) * C4 / δ ^ 4 +
    (sb.Mbb / 2) * C4 / δ ^ 2
  have hSN_lim := tendsto_SN_aux hW hs_lt sb hA'_borel
  have hlim_abs : Tendsto (fun N : ℕ => |∫ w,
      (∑ k ∈ Finset.range (N + 1),
        (A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}).indicator
          (stepDiff T sb.B F s N k) w) ∂W|)
      atTop (𝓝 |∫ w in A', D w ∂W|) :=
    continuous_abs.continuousAt.tendsto.comp hSN_lim
  have hlim_bound : Tendsto (fun N : ℕ =>
      2 * ε * ((T : ℝ) - (s : ℝ)) + Cδ * ((T : ℝ) - (s : ℝ)) ^ 2 / ((N : ℝ) + 1))
      atTop (𝓝 (2 * ε * ((T : ℝ) - (s : ℝ)))) := by
    have h0 : Tendsto (fun N : ℕ => Cδ * ((T : ℝ) - (s : ℝ)) ^ 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using h1.const_mul (Cδ * ((T : ℝ) - (s : ℝ)) ^ 2)
    simpa using tendsto_const_nhds.add h0
  have hev_le : ∀ᶠ N in atTop,
      |∫ w, (∑ k ∈ Finset.range (N + 1),
        (A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}).indicator
          (stepDiff T sb.B F s N k) w) ∂W| ≤
        2 * ε * ((T : ℝ) - (s : ℝ)) + Cδ * ((T : ℝ) - (s : ℝ)) ^ 2 / ((N : ℝ) + 1) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((T : ℝ) - (s : ℝ)) / δ)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hhδ : (hnn s T N : ℝ) ≤ δ := by
      rw [hnn_coe hs]
      have hN' : ((T : ℝ) - (s : ℝ)) / δ < (N : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact ((div_le_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hδ_pos).mp hN'
        linarith))
    have hint_k : ∀ k ∈ Finset.range (N + 1),
        Integrable ((A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}).indicator
          (stepDiff T sb.B F s N k)) W := by
      intro k _
      have hm : Measurable (stepDiff T sb.B F s N k) := by
        unfold stepDiff
        exact ((sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)).sub
          (sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable))).sub
          (measurable_const.mul (sb.hGLcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)))
      have hEb : MeasurableSet (A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}) :=
        hA'_borel.inter ((past_le_borel _ _ (measurableSet_lt_halt_past T (tgrid s T N k) R)).preimage measurable_squarePath)
      refine (Integrable.of_bound hm.aestronglyMeasurable (2 * sb.MG + (hnn s T N : ℝ) * sb.ML) (ae_of_all _ fun w => ?_)).indicator hEb
      have h1 := sb.hGcl_bound ((tgrid s T N (k + 1) : ℝ), w (tgrid s T N (k + 1)))
      have h2 := sb.hGcl_bound ((tgrid s T N k : ℝ), w (tgrid s T N k))
      have h3 := sb.hGLcl_bound ((tgrid s T N k : ℝ), w (tgrid s T N k))
      calc ‖stepDiff T sb.B F s N k w‖
          ≤ ‖Gclfun T sb.B F ((tgrid s T N (k + 1) : ℝ), w (tgrid s T N (k + 1))) -
              Gclfun T sb.B F ((tgrid s T N k : ℝ), w (tgrid s T N k))‖ +
            ‖(hnn s T N : ℝ) * GLclfun T sb.B F ((tgrid s T N k : ℝ), w (tgrid s T N k))‖ := norm_sub_le _ _
        _ ≤ (sb.MG + sb.MG) + (hnn s T N : ℝ) * sb.ML := by
            gcongr
            · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
            · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hnn s T N).coe_nonneg]
              exact mul_le_mul_of_nonneg_left h3 (hnn s T N).coe_nonneg
        _ = 2 * sb.MG + (hnn s T N : ℝ) * sb.ML := by ring
    rw [integral_finsetSum _ hint_k]
    calc |∑ k ∈ Finset.range (N + 1), ∫ w, (A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}).indicator
            (stepDiff T sb.B F s N k) w ∂W|
        ≤ ∑ k ∈ Finset.range (N + 1), |∫ w, (A' ∩ {w : Paths | tgrid s T N k < halt T R (squarePath w)}).indicator
            (stepDiff T sb.B F s N k) w ∂W| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (N + 1), (2 * ε * (hnn s T N : ℝ) + Cδ * (hnn s T N : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k hk =>
            step_bound_aux hW hs_lt hR sb hA'_past (fun _ hw => hw.2) hε hδ_pos hδ_le_r₀ hδ_lt_u hδ_lt_b hδu hδb N hhδ k hk
      _ = ((N : ℝ) + 1) * (2 * ε * (hnn s T N : ℝ) + Cδ * (hnn s T N : ℝ) ^ 2) := by
          simp [Nat.cast_add, Nat.cast_one]; ring
      _ = 2 * ε * ((T : ℝ) - (s : ℝ)) + Cδ * ((T : ℝ) - (s : ℝ)) ^ 2 / ((N : ℝ) + 1) := by
          rw [hnn_coe hs]; field_simp
  have hle_lim := le_of_tendsto_of_tendsto hlim_abs hlim_bound hev_le
  have h2ε : 2 * ε * ((T : ℝ) - (s : ℝ)) = ε' := by dsimp [ε]; field_simp
  linarith

end

end MO103755H2Proof

theorem OMA.solution : OMA.R_mo_103755_R1.H2 :=
  fun _ hW => MO103755H2Proof.solves_squarePath hW
