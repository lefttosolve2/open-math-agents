import OMAStatements.S_mo_361263
import Mathlib

namespace OMA.S_mo_361263

open Filter Topology Metric Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

private abbrev E5 := EuclideanSpace ℝ (Fin 5)

private noncomputable def e0 : E5 := EuclideanSpace.single (0 : Fin 5) (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private def domΩ : Set E5 := ball e0 1

private noncomputable def rho (x : E5) : ℝ := 1 - ‖x - e0‖ ^ 2

private noncomputable def uFun (x : E5) : ℝ := rho x / ‖x‖ ^ 2

private noncomputable def eta (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

private noncomputable def phi (n : ℕ) (x : E5) : ℝ := eta (((n : ℝ) + 1) * rho x) * uFun x

private lemma mem_domΩ_iff (x : E5) : x ∈ domΩ ↔ 0 < rho x := by
  unfold domΩ rho
  rw [Metric.mem_ball, dist_eq_norm]
  constructor
  · intro h
    have h1 : ‖x - e0‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x - e0)]
    linarith
  · intro h
    nlinarith [norm_nonneg (x - e0)]

private lemma rho_eq_inner (x : E5) : rho x = 2 * ⟪e0, x⟫ - ‖x‖ ^ 2 := by
  unfold rho
  rw [norm_sub_sq_real, norm_e0, real_inner_comm]
  ring

private lemma rho_le_two_norm {x : E5} : rho x ≤ 2 * ‖x‖ := by
  rw [rho_eq_inner]
  have hcs : ⟪e0, x⟫ ≤ ‖e0‖ * ‖x‖ := real_inner_le_norm e0 x
  rw [norm_e0, one_mul] at hcs
  nlinarith [sq_nonneg ‖x‖]

private lemma norm_pos_of_mem_domΩ {x : E5} (hx : x ∈ domΩ) : 0 < ‖x‖ := by
  have h1 : 0 < rho x := (mem_domΩ_iff x).1 hx
  linarith [rho_le_two_norm (x := x)]

private lemma norm_lt_two_of_mem_domΩ {x : E5} (hx : x ∈ domΩ) : ‖x‖ < 2 := by
  rw [domΩ, Metric.mem_ball, dist_eq_norm] at hx
  have h := norm_sub_norm_le x e0
  rw [norm_e0] at h
  linarith

private lemma domΩ_subset_ball2 : domΩ ⊆ ball (0 : E5) 2 := fun x hx => by
  rw [Metric.mem_ball, dist_zero_right]
  exact norm_lt_two_of_mem_domΩ hx

private lemma lipschitz_domΩ : LipschitzBoundary domΩ := by
  intro p hp
  have hpe : ‖p - e0‖ = 1 := by
    rw [domΩ, frontier_ball e0 (by norm_num : (1 : ℝ) ≠ 0), mem_sphere_iff_norm] at hp
    exact hp
  set e : E5 := p - e0
  have he : ‖e‖ = 1 := hpe
  let c : E5 := e0 - ⟪e, e0⟫ • e
  let g : E5 → ℝ := fun y => ⟪e, e0⟫ + Real.sqrt (max (1 / 2) (1 - (min 1 ‖y - c‖) ^ 2))
  refine ⟨1 / 2, by norm_num, e, he, 2, g, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
    simp only [Real.dist_eq, g, add_sub_add_left_eq_sub, NNReal.coe_ofNat]
    set a := min 1 ‖y₁ - c‖
    set b := min 1 ‖y₂ - c‖
    set u := max (1 / 2 : ℝ) (1 - a ^ 2)
    set v := max (1 / 2 : ℝ) (1 - b ^ 2)
    have hu : 1 / 2 ≤ u := le_max_left _ _
    have hv : 1 / 2 ≤ v := le_max_left _ _
    have hsu : 1 / 2 ≤ Real.sqrt u := by
      have : (1 / 2 : ℝ) ^ 2 ≤ u := by linarith
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt this
    have hsv : 1 / 2 ≤ Real.sqrt v := by
      have : (1 / 2 : ℝ) ^ 2 ≤ v := by linarith
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt this
    have hsqrt_lip : |Real.sqrt u - Real.sqrt v| ≤ |u - v| := by
      have hpos : 0 < Real.sqrt u + Real.sqrt v := by linarith
      have hge1 : 1 ≤ Real.sqrt u + Real.sqrt v := by linarith
      have hmul : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
        have h1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ u)
        have h2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ v)
        nlinarith
      have habs : |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) = |u - v| := by
        rw [← abs_of_pos hpos, ← abs_mul, hmul]
      nlinarith [abs_nonneg (Real.sqrt u - Real.sqrt v)]
    have hmax_lip : |u - v| ≤ |(1 - a ^ 2) - (1 - b ^ 2)| := by
      simp only [u, v]
      rw [abs_le]
      rcases le_total (1 / 2 : ℝ) (1 - a ^ 2) with ha' | ha' <;>
      rcases le_total (1 / 2 : ℝ) (1 - b ^ 2) with hb' | hb' <;>
      simp only [max_eq_right, max_eq_left, ha', hb'] <;>
      constructor <;> linarith [le_abs_self ((1 - a ^ 2) - (1 - b ^ 2)), neg_le_abs ((1 - a ^ 2) - (1 - b ^ 2))]
    have ha0 : 0 ≤ a := le_min (by norm_num) (norm_nonneg _)
    have hb0 : 0 ≤ b := le_min (by norm_num) (norm_nonneg _)
    have ha1 : a ≤ 1 := min_le_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hsq_lip : |(1 - a ^ 2) - (1 - b ^ 2)| ≤ 2 * |a - b| := by
      have heq : (1 - a ^ 2) - (1 - b ^ 2) = -(a + b) * (a - b) := by ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (a - b)]
    have hmin_lip : |a - b| ≤ |‖y₁ - c‖ - ‖y₂ - c‖| := by
      simp only [a, b]
      rw [abs_le]
      rcases le_total (1 : ℝ) ‖y₁ - c‖ with ha' | ha' <;>
      rcases le_total (1 : ℝ) ‖y₂ - c‖ with hb' | hb' <;>
      simp only [min_eq_right, min_eq_left, ha', hb'] <;>
      constructor <;> linarith [le_abs_self (‖y₁ - c‖ - ‖y₂ - c‖), neg_le_abs (‖y₁ - c‖ - ‖y₂ - c‖)]
    have hnorm_lip : |‖y₁ - c‖ - ‖y₂ - c‖| ≤ dist y₁ y₂ := by
      rw [dist_eq_norm, show y₁ - y₂ = (y₁ - c) - (y₂ - c) by abel]
      exact abs_norm_sub_norm_le _ _
    linarith
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    set s := ⟪e, x - e0⟫
    set w := (x - e0) - s • e
    have horth : ⟪w, e⟫ = 0 := by
      simp only [w, s, inner_sub_left, inner_sub_right, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      rw [real_inner_comm x e, real_inner_comm e0 e]
      ring
    have hpyth : ‖x - e0‖ ^ 2 = s ^ 2 + ‖w‖ ^ 2 := by
      have hdecomp : x - e0 = w + s • e := by simp only [w]; abel
      rw [hdecomp, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
          norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hpyth_p : ‖x - p‖ ^ 2 = (s - 1) ^ 2 + ‖w‖ ^ 2 := by
      have hdecomp : x - p = w + (s - 1) • e := by
        simp only [w, e, sub_smul, one_smul]; abel
      rw [hdecomp, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
          norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hxp_sq : ‖x - p‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (x - p)]
    have hs_pos : 0 < s := by nlinarith [sq_nonneg ‖w‖]
    have hw_lt : ‖w‖ < 1 / 2 := by nlinarith [sq_nonneg (s - 1), norm_nonneg w]
    have hw_eq : (x - ⟪e, x⟫ • e) - c = w := by
      simp only [w, s, c, inner_sub_right, sub_smul]
      abel
    have hgw : g (x - ⟪e, x⟫ • e) = ⟪e, e0⟫ + Real.sqrt (1 - ‖w‖ ^ 2) := by
      simp only [g, hw_eq]
      rw [min_eq_right (by linarith : ‖w‖ ≤ 1), max_eq_right (by nlinarith [norm_nonneg w] : (1 / 2 : ℝ) ≤ 1 - ‖w‖ ^ 2)]
    rw [hgw, domΩ, Metric.mem_ball, dist_eq_norm]
    have hs_eq : ⟪e, x⟫ - ⟪e, e0⟫ = s := by simp only [s, inner_sub_right]
    have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    constructor
    · intro hlt
      have hsq : s ^ 2 < 1 - ‖w‖ ^ 2 := by
        have : ‖x - e0‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x - e0)]
        linarith
      have hlt_s : s < Real.sqrt (1 - ‖w‖ ^ 2) := by
        rw [← Real.sqrt_sq hs_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg s) hsq
      linarith
    · intro hlt
      have hlt_s : s < Real.sqrt (1 - ‖w‖ ^ 2) := by linarith
      have hsq : s ^ 2 < 1 - ‖w‖ ^ 2 := by
        have := Real.sq_sqrt h1w
        nlinarith [Real.sqrt_nonneg (1 - ‖w‖ ^ 2)]
      nlinarith [norm_nonneg (x - e0)]

private lemma contDiff_rho : ContDiff ℝ ∞ rho := by
  unfold rho
  have hsq : ContDiff ℝ ∞ (fun x : E5 => ‖x - e0‖ ^ 2) := by
    have heq : (fun x : E5 => ‖x - e0‖ ^ 2) = fun x : E5 => ⟪x - e0, x - e0⟫ := by
      ext x; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  exact contDiff_const.sub hsq

private lemma contDiff_norm_sq : ContDiff ℝ ∞ (fun x : E5 => ‖x‖ ^ 2) := by
  have heq : (fun x : E5 => ‖x‖ ^ 2) = fun x : E5 => ⟪x, x⟫ := by
    ext x; exact (real_inner_self_eq_norm_sq _).symm
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma contDiffOn_uFun : ContDiffOn ℝ ∞ uFun domΩ := by
  unfold uFun
  refine contDiff_rho.contDiffOn.div contDiff_norm_sq.contDiffOn fun x hx => ?_
  exact pow_ne_zero 2 (norm_pos_of_mem_domΩ hx).ne'

private lemma contDiff_eta : ContDiff ℝ ∞ eta :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma eta_eq_zero_of_le_one {s : ℝ} (hs : s ≤ 1) : eta s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma eta_eq_one_of_two_le {s : ℝ} (hs : 2 ≤ s) : eta s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma eta_mem_Icc (s : ℝ) : 0 ≤ eta s ∧ eta s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma deriv_eta_eq_zero_of_le_one {s : ℝ} (hs : s ≤ 1) : deriv eta s = 0 := by
  by_cases hlt : s < 1
  · have hev : eta =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht => eta_eq_zero_of_le_one (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  · have hs1 : s = 1 := by linarith
    subst hs1
    have hcont : Continuous (deriv eta) := contDiff_eta.continuous_deriv (by simp)
    have hlim : Tendsto (deriv eta) (𝓝[<] (1 : ℝ)) (𝓝 (deriv eta 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (deriv eta) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hev : eta =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun z hz => eta_eq_zero_of_le_one (le_of_lt hz)
      rw [hev.deriv_eq, deriv_const]
    exact tendsto_nhds_unique hlim hzero

private lemma deriv_eta_eq_zero_of_two_le {s : ℝ} (hs : 2 ≤ s) : deriv eta s = 0 := by
  by_cases hgt : 2 < s
  · have hev : eta =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => eta_eq_one_of_two_le (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  · have hs2 : s = 2 := by linarith
    subst hs2
    have hcont : Continuous (deriv eta) := contDiff_eta.continuous_deriv (by simp)
    have hlim : Tendsto (deriv eta) (𝓝[>] (2 : ℝ)) (𝓝 (deriv eta 2)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (deriv eta) (𝓝[>] (2 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hev : eta =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun z hz => eta_eq_one_of_two_le (le_of_lt hz)
      rw [hev.deriv_eq, deriv_const]
    exact tendsto_nhds_unique hlim hzero

private lemma exists_bound_deriv_eta : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |deriv eta s| ≤ M := by
  have hcont : Continuous (fun s => |deriv eta s|) :=
    continuous_abs.comp (contDiff_eta.continuous_deriv (by simp))
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by norm_num : (1 : ℝ) ≤ 2)) hcont.continuousOn
  refine ⟨|deriv eta s₀|, abs_nonneg _, fun s => ?_⟩
  by_cases h1 : s ≤ 1
  · rw [deriv_eta_eq_zero_of_le_one h1, abs_zero]; exact abs_nonneg _
  · by_cases h2 : 2 ≤ s
    · rw [deriv_eta_eq_zero_of_two_le h2, abs_zero]; exact abs_nonneg _
    · exact hs₀ ⟨by linarith, by linarith⟩

private lemma contDiff_phi (n : ℕ) : ContDiff ℝ ∞ (phi n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ domΩ
  · have hu : ContDiffAt ℝ ∞ uFun x := contDiffOn_uFun.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have heta : ContDiffAt ℝ ∞ (fun y => eta (((n : ℝ) + 1) * rho y)) x :=
      (contDiff_eta.comp (contDiff_const.mul contDiff_rho)).contDiffAt
    exact heta.mul hu
  · have hrho : rho x ≤ 0 := by
      by_contra hpos
      exact hx ((mem_domΩ_iff x).2 (lt_of_not_ge hpos))
    have hlt : ((n : ℝ) + 1) * rho x < 1 := by nlinarith
    have hopen : IsOpen {y : E5 | ((n : ℝ) + 1) * rho y < 1} :=
      isOpen_lt (continuous_const.mul contDiff_rho.continuous) continuous_const
    have hev : phi n =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hlt) fun y hy => ?_
      simp only [phi, eta_eq_zero_of_le_one (le_of_lt hy), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma phi_support_props (n : ℕ) : HasCompactSupport (phi n) ∧ tsupport (phi n) ⊆ domΩ := by
  set r := Real.sqrt (1 - 1 / ((n : ℝ) + 1))
  have hr_lt : r < 1 := by
    have h1 : 1 - 1 / ((n : ℝ) + 1) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have h0 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) := by
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h0 h1
  have hsub : Function.support (phi n) ⊆ closedBall e0 r := by
    intro x hx
    simp only [Function.mem_support, phi, mul_ne_zero_iff] at hx
    have hgt : 1 < ((n : ℝ) + 1) * rho x := by
      by_contra hle
      exact hx.1 (eta_eq_zero_of_le_one (not_lt.1 hle))
    have hrho : 1 / ((n : ℝ) + 1) < rho x := (div_lt_iff₀ (by positivity)).2 (by linarith)
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - e0‖ ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1) := by unfold rho at hrho; linarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have htsub : tsupport (phi n) ⊆ closedBall e0 r :=
    closure_minimal hsub isClosed_closedBall
  have hcb_sub : closedBall e0 r ⊆ domΩ := fun x hx => by
    rw [Metric.mem_closedBall] at hx
    rw [domΩ, Metric.mem_ball]
    exact lt_of_le_of_lt hx hr_lt
  exact ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall e0 r) hsub,
         htsub.trans hcb_sub⟩

private lemma my_hasFDerivAt_norm_sq (x : E5) :
    HasFDerivAt (fun y : E5 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : E5 => ‖x + h‖ ^ 2 - ‖x‖ ^ 2 - ((2 : ℝ) • innerSL ℝ x) h) = fun h => ‖h‖ ^ 2 := by
    ext h
    rw [norm_add_sq_real]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E5) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg h]

private lemma hasFDerivAt_rho (x : E5) :
    HasFDerivAt rho (-((2 : ℝ) • innerSL ℝ (x - e0))) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : E5 => rho (x + h) - rho x - (-((2 : ℝ) • innerSL ℝ (x - e0))) h) =
      fun h => -(‖h‖ ^ 2) := by
    ext h
    unfold rho
    have hadd : x + h - e0 = (x - e0) + h := by abel
    rw [hadd, norm_add_sq_real]
    simp only [neg_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    ring
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E5) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg h]

private lemma norm_fderiv_rho_le {x : E5} (hx : x ∈ domΩ) : ‖fderiv ℝ rho x‖ ≤ 2 := by
  rw [(hasFDerivAt_rho x).fderiv, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num),
      innerSL_apply_norm]
  rw [domΩ, Metric.mem_ball, dist_eq_norm] at hx
  linarith

private lemma norm_fderiv_uFun_le {x : E5} (hx : x ∈ domΩ) :
    ‖fderiv ℝ uFun x‖ ≤ 6 / ‖x‖ ^ 2 := by
  have hxpos : 0 < ‖x‖ := norm_pos_of_mem_domΩ hx
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hxpos.ne'
  have hinv := HasDerivAt.comp_hasFDerivAt (f := fun y : E5 => ‖y‖ ^ 2) (h₂ := Inv.inv) x
    (hasDerivAt_inv hx2) (my_hasFDerivAt_norm_sq x)
  have hdu : HasFDerivAt uFun
      (rho x • ((-((‖x‖ ^ 2) ^ 2)⁻¹ : ℝ) • ((2 : ℝ) • innerSL ℝ x)) +
        (‖x‖ ^ 2)⁻¹ • (-((2 : ℝ) • innerSL ℝ (x - e0)))) x := by
    have h := (hasFDerivAt_rho x).mul hinv
    have hfun : (fun y : E5 => rho y * (‖y‖ ^ 2)⁻¹) = uFun := by
      ext y; simp [uFun, div_eq_mul_inv]
    simpa [Function.comp_def, Pi.mul_def, hfun] using h
  rw [hdu.fderiv]
  have hxe : ‖x - e0‖ < 1 := by rwa [domΩ, Metric.mem_ball, dist_eq_norm] at hx
  have hrho_pos : 0 < rho x := (mem_domΩ_iff x).1 hx
  have hrho_le : rho x ≤ 2 * ‖x‖ := rho_le_two_norm
  calc ‖rho x • ((-((‖x‖ ^ 2) ^ 2)⁻¹ : ℝ) • ((2 : ℝ) • innerSL ℝ x)) +
          (‖x‖ ^ 2)⁻¹ • (-((2 : ℝ) • innerSL ℝ (x - e0)))‖
      ≤ ‖rho x • ((-((‖x‖ ^ 2) ^ 2)⁻¹ : ℝ) • ((2 : ℝ) • innerSL ℝ x))‖ +
          ‖(‖x‖ ^ 2)⁻¹ • (-((2 : ℝ) • innerSL ℝ (x - e0)))‖ := norm_add_le _ _
    _ = rho x * (((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ‖x‖)) + (‖x‖ ^ 2)⁻¹ * (2 * ‖x - e0‖) := by
        rw [norm_smul, norm_smul, norm_neg, norm_smul, norm_smul, norm_neg, norm_smul,
            Real.norm_of_nonneg hrho_pos.le, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by positivity),
            innerSL_apply_norm, innerSL_apply_norm]
    _ ≤ (2 * ‖x‖) * (((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ‖x‖)) + (‖x‖ ^ 2)⁻¹ * 2 := by
        have h1 : rho x * (((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ‖x‖)) ≤
            (2 * ‖x‖) * (((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ‖x‖)) :=
          mul_le_mul_of_nonneg_right hrho_le (by positivity)
        have h2 : (‖x‖ ^ 2)⁻¹ * (2 * ‖x - e0‖) ≤ (‖x‖ ^ 2)⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ = 6 / ‖x‖ ^ 2 := by field_simp [hxpos.ne']; ring

private lemma integrable_inv_norm_pow4 :
    IntegrableOn (fun x : E5 => ‖x‖ ^ (-4 : ℝ)) domΩ volume := by
  have hball : IntegrableOn (fun x : E5 => ‖x‖ ^ (-4 : ℝ)) (ball (0 : E5) 2) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 4) ?_ ?_ ?_ ?_
    · rw [finrank_euclideanSpace_fin]; norm_num
    · rw [finrank_euclideanSpace_fin]; norm_num
    · refine Eventually.of_forall fun x => ?_
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    · exact (continuous_norm.measurable.pow_const (-4 : ℝ)).aestronglyMeasurable
  exact hball.mono_set domΩ_subset_ball2

private lemma memH10_uFun : MemH10 domΩ uFun := by
  refine ⟨phi, fderiv ℝ uFun, fun n => ⟨contDiff_phi n, (phi_support_props n).1, (phi_support_props n).2⟩, ?_, ?_⟩
  · have hbound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict domΩ),
        ‖phi n x - uFun x‖ₑ ^ 2 ≤ ENNReal.ofReal (16 * ‖x‖ ^ (-4 : ℝ)) := by
      intro n
      refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx => ?_
      have hxpos : 0 < ‖x‖ := norm_pos_of_mem_domΩ hx
      have hx2 : ‖x‖ < 2 := norm_lt_two_of_mem_domΩ hx
      have hrho_pos : 0 < rho x := (mem_domΩ_iff x).1 hx
      have hrho_le : rho x ≤ 2 * ‖x‖ := rho_le_two_norm
      have heta_b := eta_mem_Icc (((n : ℝ) + 1) * rho x)
      have hnorm_le : ‖phi n x - uFun x‖ ^ 2 ≤ 16 * ‖x‖ ^ (-4 : ℝ) := by
        have h1 : phi n x - uFun x = (eta (((n : ℝ) + 1) * rho x) - 1) * uFun x := by
          unfold phi; ring
        rw [h1, Real.norm_eq_abs, sq_abs, mul_pow]
        have h2 : (eta (((n : ℝ) + 1) * rho x) - 1) ^ 2 ≤ 1 := by nlinarith
        have hu_le : uFun x ^ 2 ≤ 4 / ‖x‖ ^ 2 := by
          unfold uFun
          rw [div_pow]
          have : rho x ^ 2 ≤ 4 * ‖x‖ ^ 2 := by nlinarith
          calc rho x ^ 2 / (‖x‖ ^ 2) ^ 2 ≤ (4 * ‖x‖ ^ 2) / (‖x‖ ^ 2) ^ 2 :=
                div_le_div_of_nonneg_right this (by positivity)
            _ = 4 / ‖x‖ ^ 2 := by field_simp [hxpos.ne']
        have h4 : 4 / ‖x‖ ^ 2 ≤ 16 * ‖x‖ ^ (-4 : ℝ) := by
          rw [Real.rpow_neg hxpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [div_le_iff₀ (by positivity)]
          have : ‖x‖ ^ 2 ≤ 4 := by nlinarith
          have : 4 ≤ 16 * (‖x‖ ^ 4)⁻¹ * ‖x‖ ^ 2 := by
            have heq : 16 * (‖x‖ ^ 4)⁻¹ * ‖x‖ ^ 2 = 16 / ‖x‖ ^ 2 := by field_simp [hxpos.ne']
            rw [heq, le_div_iff₀ (by positivity)]
            linarith
          linarith
        calc (eta (((n : ℝ) + 1) * rho x) - 1) ^ 2 * uFun x ^ 2
            ≤ 1 * (4 / ‖x‖ ^ 2) := mul_le_mul h2 hu_le (sq_nonneg _) (by norm_num)
          _ = 4 / ‖x‖ ^ 2 := one_mul _
          _ ≤ 16 * ‖x‖ ^ (-4 : ℝ) := h4
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hnorm_le
    have hdom_fin : ∫⁻ x in domΩ, ENNReal.ofReal (16 * ‖x‖ ^ (-4 : ℝ)) ≠ ⊤ := by
      have hint := (integrable_inv_norm_pow4.const_mul 16).2
      rw [hasFiniteIntegral_iff_enorm] at hint
      refine ne_of_lt (lt_of_le_of_lt ?_ hint)
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))]
    have hlim : ∀ᵐ x ∂(volume.restrict domΩ),
        Tendsto (fun n => ‖phi n x - uFun x‖ₑ ^ 2) atTop (𝓝 0) := by
      refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx => ?_
      have hrho_pos : 0 < rho x := (mem_domΩ_iff x).1 hx
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / rho x)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hge2 : 2 ≤ ((n : ℝ) + 1) * rho x := by
        have h1 : 2 / rho x < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have := (div_lt_iff₀ hrho_pos).1 h1
        linarith
      simp [phi, eta_eq_one_of_two_le hge2]
    have hmeas : ∀ n, Measurable (fun x : E5 => ‖phi n x - uFun x‖ₑ ^ 2) := fun n =>
      (((contDiff_phi n).continuous.measurable.sub
        (contDiff_rho.continuous.measurable.div contDiff_norm_sq.continuous.measurable)).enorm).pow_const 2
    have ht := tendsto_lintegral_of_dominated_convergence
      (fun x => ENNReal.ofReal (16 * ‖x‖ ^ (-4 : ℝ))) hmeas hbound hdom_fin hlim
    simpa using ht
  · obtain ⟨Mη, hMη_nn, hMη⟩ := exists_bound_deriv_eta
    set C := (6 + 4 * Mη) ^ 2
    have hbound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict domΩ),
        ‖fderiv ℝ (phi n) x - fderiv ℝ uFun x‖ₑ ^ 2 ≤ ENNReal.ofReal (C * ‖x‖ ^ (-4 : ℝ)) := by
      intro n
      refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx => ?_
      have hxpos : 0 < ‖x‖ := norm_pos_of_mem_domΩ hx
      have hrho_pos : 0 < rho x := (mem_domΩ_iff x).1 hx
      have hdu_at : HasFDerivAt uFun (fderiv ℝ uFun x) x :=
        ((contDiffOn_uFun.differentiableOn (by simp)).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx)).hasFDerivAt
      have hdrho_at : HasFDerivAt rho (fderiv ℝ rho x) x :=
        (hasFDerivAt_rho x).differentiableAt.hasFDerivAt
      have hd_scaled : HasFDerivAt (fun y => ((n : ℝ) + 1) * rho y) (((n : ℝ) + 1) • fderiv ℝ rho x) x :=
        hdrho_at.const_mul ((n : ℝ) + 1)
      have hd_eta : HasDerivAt eta (deriv eta (((n : ℝ) + 1) * rho x)) (((n : ℝ) + 1) * rho x) :=
        (contDiff_eta.differentiable (by simp) _).hasDerivAt
      have hd_comp : HasFDerivAt (fun y => eta (((n : ℝ) + 1) * rho y))
          (deriv eta (((n : ℝ) + 1) * rho x) • (((n : ℝ) + 1) • fderiv ℝ rho x)) x :=
        HasDerivAt.comp_hasFDerivAt (f := fun y => ((n : ℝ) + 1) * rho y) (h₂ := eta) x hd_eta hd_scaled
      have hd_phi : HasFDerivAt (phi n)
          (eta (((n : ℝ) + 1) * rho x) • fderiv ℝ uFun x +
            uFun x • (deriv eta (((n : ℝ) + 1) * rho x) • (((n : ℝ) + 1) • fderiv ℝ rho x))) x :=
        hd_comp.mul hdu_at
      have hdiff : fderiv ℝ (phi n) x - fderiv ℝ uFun x =
          (eta (((n : ℝ) + 1) * rho x) - 1) • fderiv ℝ uFun x +
            (deriv eta (((n : ℝ) + 1) * rho x) * (((n : ℝ) + 1) * uFun x)) • fderiv ℝ rho x := by
        rw [hd_phi.fderiv]
        ext v
        simp [sub_smul, mul_smul]
        ring
      have hterm1 : ‖(eta (((n : ℝ) + 1) * rho x) - 1) • fderiv ℝ uFun x‖ ≤ 6 / ‖x‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        have he := eta_mem_Icc (((n : ℝ) + 1) * rho x)
        have h1 : |eta (((n : ℝ) + 1) * rho x) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        calc |eta (((n : ℝ) + 1) * rho x) - 1| * ‖fderiv ℝ uFun x‖
            ≤ 1 * (6 / ‖x‖ ^ 2) := mul_le_mul h1 (norm_fderiv_uFun_le hx) (norm_nonneg _) (by norm_num)
          _ = 6 / ‖x‖ ^ 2 := one_mul _
      have hterm2 : ‖(deriv eta (((n : ℝ) + 1) * rho x) * (((n : ℝ) + 1) * uFun x)) • fderiv ℝ rho x‖ ≤
          (4 * Mη) / ‖x‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        by_cases h2 : 2 ≤ ((n : ℝ) + 1) * rho x
        · rw [deriv_eta_eq_zero_of_two_le h2, abs_zero, zero_mul, zero_mul]
          positivity
        · have hlt2 : ((n : ℝ) + 1) * rho x < 2 := not_le.1 h2
          have hu_bd : |((n : ℝ) + 1) * uFun x| ≤ 2 / ‖x‖ ^ 2 := by
            unfold uFun
            rw [abs_of_nonneg (by positivity)]
            have : ((n : ℝ) + 1) * (rho x / ‖x‖ ^ 2) = (((n : ℝ) + 1) * rho x) / ‖x‖ ^ 2 := by ring
            rw [this]
            exact div_le_div_of_nonneg_right hlt2.le (sq_nonneg _)
          have hdr := norm_fderiv_rho_le hx
          have hde := hMη (((n : ℝ) + 1) * rho x)
          calc |deriv eta (((n : ℝ) + 1) * rho x)| * |((n : ℝ) + 1) * uFun x| * ‖fderiv ℝ rho x‖
              ≤ (Mη * (2 / ‖x‖ ^ 2)) * 2 :=
                mul_le_mul (mul_le_mul hde hu_bd (abs_nonneg _) hMη_nn) hdr (norm_nonneg _) (by positivity)
            _ = (4 * Mη) / ‖x‖ ^ 2 := by ring
      have hnorm : ‖fderiv ℝ (phi n) x - fderiv ℝ uFun x‖ ≤ (6 + 4 * Mη) / ‖x‖ ^ 2 := by
        rw [hdiff]
        calc ‖(eta (((n : ℝ) + 1) * rho x) - 1) • fderiv ℝ uFun x +
                (deriv eta (((n : ℝ) + 1) * rho x) * (((n : ℝ) + 1) * uFun x)) • fderiv ℝ rho x‖
            ≤ ‖(eta (((n : ℝ) + 1) * rho x) - 1) • fderiv ℝ uFun x‖ +
                ‖(deriv eta (((n : ℝ) + 1) * rho x) * (((n : ℝ) + 1) * uFun x)) • fderiv ℝ rho x‖ :=
              norm_add_le _ _
          _ ≤ 6 / ‖x‖ ^ 2 + (4 * Mη) / ‖x‖ ^ 2 := add_le_add hterm1 hterm2
          _ = (6 + 4 * Mη) / ‖x‖ ^ 2 := by ring
      have hsq : ‖fderiv ℝ (phi n) x - fderiv ℝ uFun x‖ ^ 2 ≤ C * ‖x‖ ^ (-4 : ℝ) := by
        have h1 : ‖fderiv ℝ (phi n) x - fderiv ℝ uFun x‖ ^ 2 ≤ ((6 + 4 * Mη) / ‖x‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        refine le_trans h1 ?_
        rw [div_pow, Real.rpow_neg hxpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simp only [C]
        field_simp [hxpos.ne']
        ring_nf
        rfl
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hsq
    have hdom_fin : ∫⁻ x in domΩ, ENNReal.ofReal (C * ‖x‖ ^ (-4 : ℝ)) ≠ ⊤ := by
      have hint := (integrable_inv_norm_pow4.const_mul C).2
      rw [hasFiniteIntegral_iff_enorm] at hint
      refine ne_of_lt (lt_of_le_of_lt ?_ hint)
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))]
    have hlim : ∀ᵐ x ∂(volume.restrict domΩ),
        Tendsto (fun n => ‖fderiv ℝ (phi n) x - fderiv ℝ uFun x‖ₑ ^ 2) atTop (𝓝 0) := by
      refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx => ?_
      have hrho_pos : 0 < rho x := (mem_domΩ_iff x).1 hx
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / rho x)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hgt2 : 2 < ((n : ℝ) + 1) * rho x := by
        have h1 : 2 / rho x < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have := (div_lt_iff₀ hrho_pos).1 h1
        linarith
      have hopen : IsOpen {y : E5 | 2 < ((n : ℝ) + 1) * rho y} :=
        isOpen_lt continuous_const (continuous_const.mul contDiff_rho.continuous)
      have hev : phi n =ᶠ[𝓝 x] uFun := by
        refine Filter.eventually_of_mem (hopen.mem_nhds hgt2) fun y hy => ?_
        simp only [phi, eta_eq_one_of_two_le (le_of_lt hy), one_mul]
      rw [hev.fderiv_eq, sub_self, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_pow (by norm_num)]
    have hmeas : ∀ n, Measurable (fun x : E5 => ‖fderiv ℝ (phi n) x - fderiv ℝ uFun x‖ₑ ^ 2) := fun n => by
      have hm1 : Measurable (fderiv ℝ (phi n)) :=
        ((contDiff_phi n).continuous_fderiv (by simp)).measurable
      have hm2 : Measurable (fderiv ℝ uFun) := measurable_fderiv ℝ uFun
      exact ((hm1.sub hm2).enorm).pow_const 2
    have ht := tendsto_lintegral_of_dominated_convergence
      (fun x => ENNReal.ofReal (C * ‖x‖ ^ (-4 : ℝ))) hmeas hbound hdom_fin hlim
    simpa using ht

theorem w_disproof :
    ¬ (∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → LipschitzBoundary Ω →
        ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ u Ω → MemH10 Ω u →
          ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (closure Ω) ∧ ∀ x ∈ Ω, v x = u x) := by
  intro H
  have hopen : IsOpen domΩ := Metric.isOpen_ball
  have hconn : IsConnected domΩ := (convex_ball e0 1).isConnected (Metric.nonempty_ball.2 zero_lt_one)
  have hbdd : Bornology.IsBounded domΩ := Metric.isBounded_ball
  obtain ⟨v, hv_cont, hvu⟩ := H 5 domΩ hopen hconn hbdd lipschitz_domΩ uFun contDiffOn_uFun memH10_uFun
  have h0_cl : (0 : E5) ∈ closure domΩ := by
    rw [domΩ, closure_ball e0 (by norm_num : (1 : ℝ) ≠ 0), mem_closedBall, dist_zero_left, norm_e0]
  have hray_mem : ∀ t : ℝ, 0 < t → t < 1 → t • e0 ∈ domΩ := fun t ht0 ht1 => by
    rw [domΩ, Metric.mem_ball, dist_eq_norm,
        show t • e0 - e0 = (t - 1) • e0 by rw [sub_smul, one_smul],
        norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hray_val : ∀ t : ℝ, 0 < t → t < 1 → v (t • e0) = 2 / t - 1 := fun t ht0 ht1 => by
    rw [hvu (t • e0) (hray_mem t ht0 ht1)]
    unfold uFun rho
    rw [show t • e0 - e0 = (t - 1) • e0 by rw [sub_smul, one_smul],
        norm_smul, norm_smul, norm_e0, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    field_simp [ht0.ne']
    ring
  have htend : Tendsto (fun t : ℝ => t • e0) (𝓝[>] (0 : ℝ)) (𝓝[closure domΩ] (0 : E5)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => t • e0) := continuous_id.smul continuous_const
      simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact subset_closure (hray_mem t ht.1 ht.2)
  have hv_lim : Tendsto (fun t : ℝ => v (t • e0)) (𝓝[>] (0 : ℝ)) (𝓝 (v 0)) :=
    (hv_cont 0 h0_cl).tendsto.comp htend
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), v (t • e0) < v 0 + 1 :=
    (tendsto_order.1 hv_lim).2 (v 0 + 1) (by linarith)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (min 1 (1 / (max (v 0) 0 + 2))) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity))
  obtain ⟨t, ht1, ht2⟩ := (hev.and hsmall).exists
  have ht_pos : 0 < t := ht2.1
  have ht_lt1 : t < 1 := lt_of_lt_of_le ht2.2 (min_le_left _ _)
  have ht_lt2 : t < 1 / (max (v 0) 0 + 2) := lt_of_lt_of_le ht2.2 (min_le_right _ _)
  rw [hray_val t ht_pos ht_lt1] at ht1
  have h1 : max (v 0) 0 + 2 < 1 / t := by
    rw [lt_div_iff₀ ht_pos]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < max (v 0) 0 + 2)).1 ht_lt2
    linarith
  have h2 : 1 / t < 2 / t := by
    rw [div_lt_div_iff_of_pos_right ht_pos]; norm_num
  linarith [le_max_left (v 0) 0, le_max_right (v 0) 0]

end OMA.S_mo_361263

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361263.main) := OMA.S_mo_361263.w_disproof
