import OMAStatements.S_mo_202399
import Mathlib

open Function Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace OMA_Helpers

open OMA.S_mo_202399

private theorem centre_mem : centre ∈ halfPlane := by
  change 1 < (2 : ℂ).re
  norm_num

private theorem halfPlane_open : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem halfPlane_convex : Convex ℝ halfPlane :=
  convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 1

private theorem abscissa_lt {x : ℕ → ℂ}
    (hx : ∃ M : ℝ, ∀ n ≠ 0, ‖x n‖ ≤ M) {z : ℂ} (hz : z ∈ halfPlane) :
    LSeries.abscissaOfAbsConv x < z.re :=
  (LSeries.abscissaOfAbsConv_le_of_le_const hx).trans_lt (by exact_mod_cast hz)

private theorem lseries_analytic {x : ℕ → ℂ}
    (hx : ∃ M : ℝ, ∀ n ≠ 0, ‖x n‖ ≤ M) : AnalyticOnNhd ℂ (LSeries x) halfPlane :=
  fun z hz => LSeries_analyticOnNhd x z (abscissa_lt hx hz)

private theorem multiplier_analytic {d : ℂ → ℤ} {z : ℂ} (hd : 0 ≤ d z) :
    AnalyticAt ℂ (multiplier d) z :=
  Function.FactorizedRational.analyticAt hd

private theorem coefficient_eq {x : ℕ → ℂ} {d : ℂ → ℤ}
    (hx : ∃ M : ℝ, ∀ n ≠ 0, ‖x n‖ ≤ M) (hd : 0 ≤ d centre) (n : ℕ) :
    productCoefficient x d n =
      iteratedDeriv n (multiplier d * LSeries x) centre / (n.factorial : ℂ) := by
  rw [productCoefficient, iteratedDeriv_mul (multiplier_analytic hd).contDiffAt
    (lseries_analytic hx centre centre_mem).contDiffAt]
  simp only [moment, LSeries_iteratedDeriv _ (abscissa_lt hx centre_mem)]

private theorem scalar_series {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {z : ℂ} {R : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p z R) :
    p = FormalMultilinearSeries.ofScalars ℂ (fun n =>
      iteratedDeriv n f z / (n.factorial : ℂ)) := by
  ext n
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  congr 1
  change p n (fun _ => 1) = FormalMultilinearSeries.ofScalars ℂ
    (fun n => iteratedDeriv n f z / (n.factorial : ℂ)) n (fun _ => 1)
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
  rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm]
  simpa only [nsmul_eq_mul, iteratedDeriv_eq_iteratedFDeriv] using hp.factorial_smul (1 : ℂ) n

private theorem product_series_eq {x : ℕ → ℂ} {d : ℂ → ℤ}
    (hx : ∃ M : ℝ, ∀ n ≠ 0, ‖x n‖ ≤ M) (hd : 0 ≤ d centre)
    {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p centre R)
    (he : f =ᶠ[𝓝 centre] multiplier d * LSeries x) :
    p = productSeries x d := by
  rw [scalar_series hp, productSeries]
  congr 1
  funext n
  rw [coefficient_eq hx hd, he.iteratedDeriv_eq]

private theorem nf_identity {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U)
    (hU : IsPreconnected U) (hc : centre ∈ U) (he : f =ᶠ[𝓝 centre] g) :
    EqOn f g U := by
  have hc' : meromorphicOrderAt (f - g) centre = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
    simpa [Pi.sub_apply, sub_eq_zero] using hz
  intro z hz
  have ho : meromorphicOrderAt (f - g) z = ⊤ := by
    by_contra hn
    exact (hf.meromorphicOn.sub hg.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      hU hz hc hn hc'
  have he' : f =ᶠ[𝓝[≠] z] g := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp ho] with w hw
    simpa [Pi.sub_apply, sub_eq_zero] using hw
  exact ((hf hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hz) |>.mp he').eq_of_nhds

private theorem forward {x : ℕ → ℂ}
    (hx : ∃ M : ℝ, ∀ n ≠ 0, ‖x n‖ ≤ M)
    {F : ℂ → ℂ} (hF : Meromorphic F) (heF : EqOn F (LSeries x) halfPlane)
    (r : ℝ≥0) :
    ∃ d : ℂ → ℤ, d.HasFiniteSupport ∧ (∀ a, 0 ≤ d a) ∧ d centre = 0 ∧
      ∃ C : ℝ, ∀ n, ‖productCoefficient x d n‖ * (r : ℝ) ^ n ≤ C := by
  let R : ℝ≥0 := r + 1
  let U := closedBall centre (R : ℝ)
  let D := MeromorphicOn.divisor F U
  let d : ℂ → ℤ := fun z => max 0 (-D z)
  have hR : 0 < R := by dsimp [R]; positivity
  have hc : centre ∈ ball centre (R : ℝ) := mem_ball_self (by exact_mod_cast hR)
  have hD : D.support.Finite := D.finiteSupport (isCompact_closedBall centre (R : ℝ))
  have hd : d.HasFiniteSupport := hD.subset (by
    intro z hz
    change d z ≠ 0 at hz
    change D z ≠ 0
    intro he
    exact hz (by simp [d, he]))
  have hd_nonneg (z : ℂ) : 0 ≤ d z := le_max_left _ _
  have hF_analytic : AnalyticOnNhd ℂ F halfPlane :=
    (analyticOnNhd_congr halfPlane_open heF).mpr (lseries_analytic hx)
  have hd_apply {z : ℂ} (hz : z ∈ U) :
      d z = max 0 (-(meromorphicOrderAt F z).untop₀) := by
    dsimp [d, D]
    rw [hF.meromorphicOn.divisor_apply hz]
  have hdc : d centre = 0 := by
    rw [hd_apply (ball_subset_closedBall hc), max_eq_left]
    exact neg_nonpos.mpr
      (WithTop.untop₀_nonneg.mpr (hF_analytic centre centre_mem).meromorphicOrderAt_nonneg)
  let P := multiplier d * F
  have hP : MeromorphicOn P U :=
    fun z _ => (multiplier_analytic (hd_nonneg z)).meromorphicAt.mul (hF z)
  let G := toMeromorphicNFOn P U
  have hG : AnalyticOnNhd ℂ G U := by
    intro z hz
    apply ((meromorphicNFOn_toMeromorphicNFOn P U) hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hP hz]
    change 0 ≤ meromorphicOrderAt (multiplier d * F) z
    rw [meromorphicOrderAt_mul (multiplier_analytic (hd_nonneg z)).meromorphicAt (hF z)]
    have ho : meromorphicOrderAt (multiplier d) z = d z :=
      Function.FactorizedRational.meromorphicOrderAt_eq d hd
    rw [ho, hd_apply hz]
    by_cases htop : meromorphicOrderAt F z = ⊤
    · simp [htop]
    · lift meromorphicOrderAt F z to ℤ using htop with m hm
      rw [WithTop.untop₀_coe, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
      have := le_max_right (0 : ℤ) (-m)
      omega
  have he : G =ᶠ[𝓝 centre] multiplier d * LSeries x := by
    filter_upwards [isOpen_ball.mem_nhds hc, halfPlane_open.mem_nhds centre_mem] with z hz hz'
    change toMeromorphicNFOn P U z = multiplier d z * LSeries x z
    have han : AnalyticAt ℂ P z :=
      (multiplier_analytic (hd_nonneg z)).mul (hF_analytic z hz')
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hP (ball_subset_closedBall hz),
      toMeromorphicNFAt_eq_self.mpr han.meromorphicNFAt]
    change multiplier d z * F z = multiplier d z * LSeries x z
    rw [heF hz']
  have hG_diff : DifferentiableOn ℂ G (closedBall centre (R : ℝ)) :=
    fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  have hp := hG_diff.hasFPowerSeriesOnBall hR
  have hrad : (R : ℝ≥0∞) ≤ (productSeries x d).radius :=
    product_series_eq hx (hd_nonneg centre) hp he ▸ hp.r_le
  have hrR : (r : ℝ≥0∞) < R := by
    rw [ENNReal.coe_lt_coe]
    exact lt_add_of_pos_right r zero_lt_one
  obtain ⟨C, -, hC⟩ := (productSeries x d).norm_mul_pow_le_of_lt_radius (hrR.trans_le hrad)
  refine ⟨d, hd, hd_nonneg, hdc, C, fun n => ?_⟩
  simpa only [productSeries, FormalMultilinearSeries.ofScalars_norm] using hC n

private theorem chart {x : ℕ → ℂ}
    (hx : ∃ M : ℝ, ∀ n ≠ 0, ‖x n‖ ≤ M)
    {r : ℝ≥0} (hr : 0 < r) {d : ℂ → ℤ}
    (hd : ∀ a, 0 ≤ d a) (hc : d centre = 0)
    {C : ℝ} (hC : ∀ n, ‖productCoefficient x d n‖ * (r : ℝ) ^ n ≤ C) :
    ∃ G : ℂ → ℂ, MeromorphicNFOn G (ball centre (r : ℝ)) ∧ G =ᶠ[𝓝 centre] LSeries x := by
  let p := productSeries x d
  let H := fun z => p.sum (z - centre)
  have hr' : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr hr
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound C
    simpa only [p, productSeries, FormalMultilinearSeries.ofScalars_norm] using hC
  have hH : HasFPowerSeriesOnBall H p centre (r : ℝ≥0∞) := by
    simpa only [zero_add] using
      (((p.hasFPowerSeriesOnBall (hr'.trans_le hrad)).mono hr' hrad).comp_sub centre)
  have hA : AnalyticAt ℂ (multiplier d * LSeries x) centre :=
    (multiplier_analytic (hd centre)).mul (lseries_analytic hx centre centre_mem)
  obtain ⟨q, s, hq⟩ := hA
  have hqp : q = p := product_series_eq hx (hd centre) hq Filter.EventuallyEq.rfl
  subst q
  have he : H =ᶠ[𝓝 centre] multiplier d * LSeries x := by
    filter_upwards [hH.eventually_hasSum_sub, hq.eventually_hasSum_sub] with z h₁ h₂
    exact h₁.unique h₂
  let U := ball centre (r : ℝ)
  let Q := H / multiplier d
  have hQ : MeromorphicOn Q U := by
    intro z hz
    have hz' : z ∈ eball centre (r : ℝ≥0∞) := by rwa [eball_coe]
    exact (hH.analyticAt_of_mem hz').meromorphicAt.div
      (multiplier_analytic (hd z)).meromorphicAt
  refine ⟨toMeromorphicNFOn Q U, meromorphicNFOn_toMeromorphicNFOn Q U, ?_⟩
  have hne : multiplier d centre ≠ 0 := Function.FactorizedRational.ne_zero hc
  have hnear := (multiplier_analytic (hd centre)).continuousAt.eventually_ne hne
  filter_upwards [he, hnear, eball_mem_nhds centre hr'] with z hz hne' hz'
  have hzU : z ∈ U := by simpa only [U, eball_coe] using hz'
  have hQA : AnalyticAt ℂ Q z :=
    (hH.analyticAt_of_mem hz').div (multiplier_analytic (hd z)) hne'
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hQ hzU,
    toMeromorphicNFAt_eq_self.mpr hQA.meromorphicNFAt]
  change H z / multiplier d z = LSeries x z
  change H z = multiplier d z * LSeries x z at hz
  rw [div_eq_iff hne', hz, mul_comm]

private theorem backward {x : ℕ → ℂ}
    (hx : ∃ M : ℝ, ∀ n ≠ 0, ‖x n‖ ≤ M)
    (h : ∀ r : ℝ≥0, 0 < r → ∃ d : ℂ → ℤ, d.HasFiniteSupport ∧
      (∀ a, 0 ≤ d a) ∧ d centre = 0 ∧
      ∃ C : ℝ, ∀ n, ‖productCoefficient x d n‖ * (r : ℝ) ^ n ≤ C) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧ EqOn F (LSeries x) halfPlane := by
  classical
  let R (z : ℂ) : ℝ≥0 := nndist z centre + 1
  let U (z : ℂ) := ball centre (R z : ℝ)
  have hR (z : ℂ) : 0 < R z := by dsimp [R]; positivity
  have hcharts (z : ℂ) :
      ∃ G : ℂ → ℂ, MeromorphicNFOn G (U z) ∧ G =ᶠ[𝓝 centre] LSeries x := by
    obtain ⟨d, -, hd, hc, C, hC⟩ := h (R z) (hR z)
    exact chart hx (hR z) hd hc hC
  choose G hG heG using hcharts
  have hcentre (z : ℂ) : centre ∈ U z :=
    mem_ball_self (by exact_mod_cast hR z)
  have hzU (z : ℂ) : z ∈ U z := by
    change dist z centre < ((nndist z centre + 1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_add, coe_nndist, NNReal.coe_one]
    linarith
  have hconv (z : ℂ) : Convex ℝ (U z) := convex_ball _ _
  have hagree (z w : ℂ) : EqOn (G z) (G w) (U z ∩ U w) :=
    nf_identity (fun t ht => hG z ht.1) (fun t ht => hG w ht.2)
      ((hconv z).inter (hconv w)).isPreconnected ⟨hcentre z, hcentre w⟩
      ((heG z).trans (heG w).symm)
  refine ⟨fun z => G z z, ?_, ?_⟩
  · intro z
    apply ((hG z (hzU z)).meromorphicAt).congr
    apply Filter.EventuallyEq.filter_mono _ nhdsWithin_le_nhds
    filter_upwards [isOpen_ball.mem_nhds (hzU z)] with w hw
    exact hagree z w ⟨hw, hzU w⟩
  · intro z hz
    exact nf_identity (fun t ht => hG z ht.1)
      (fun t ht => (lseries_analytic hx t ht.2).meromorphicNFAt)
      ((hconv z).inter halfPlane_convex).isPreconnected ⟨hcentre z, centre_mem⟩
      (heG z) ⟨hzU z, hz⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_202399.main := by
  intro x hx
  constructor
  · rintro ⟨F, hF, heF⟩ r _
    exact OMA_Helpers.forward hx hF heF r
  · exact OMA_Helpers.backward hx
