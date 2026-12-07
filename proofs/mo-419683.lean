import OMAStatements.S_mo_419683

/-!
# Counterexample to MathOverflow 419683

We refute the general estimate `‖∫ exp(2π i v·ξ - i w |ξ|^2) η(ξ/N) (1 + |ξ|^2)^{-s} dξ‖ ≤ C / ‖v‖^m`
for `s > 0` by taking `d = 1`, `s = 1 / 8`, `v = e₀` (`‖v‖ = 1`), `η` a standard `ContDiffBump 0`
cutoff with `rIn = 1`, `rOut = 3 / 2`, `N = 10 / w`, and small `w > 0`.

After shifting `ξ = π / w + u` (`ξ₀ = π / w`), the stationary point sits at `u = 0` with
amplitude `~ (π / w)^{-1/4}` and Fresnel width `A = √(π / (2 w))`. On `[-A, A]`,
`cos(w u^2) + sin(w u^2) ≥ 1`, giving `re - im ≥ 1.98 A ξ₀^{-1/4}`. Integration by parts
bounds both tails by `< 1.70 A ξ₀^{-1/4} + O(1)`, leaving growth `≳ w^{-1/4} → ∞` as `w → 0⁺`.
-/

namespace OMA.P_mo_419683

open MeasureTheory Filter Asymptotics
open scoped Topology

abbrev E1 := OMA.S_mo_419683.E 1

noncomputable def pt1 (x : ℝ) : E1 :=
  WithLp.toLp 2 (fun _ : Fin 1 => x)

def e0 : E1 :=
  WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))

lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have h0 : e0 0 = (0 : E1) 0 := congrArg (fun z : E1 => z 0) h
  norm_num [e0] at h0

lemma norm_e0 : ‖e0‖ = 1 := by
  have hsq : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e0]
  nlinarith [norm_nonneg e0]

lemma norm_pt1 (x : ℝ) : ‖pt1 x‖ = |x| := by
  have hsq : ‖pt1 x‖ ^ 2 = x ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [pt1]
  rw [← sq_abs x] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

lemma norm_sq_pt1 (x : ℝ) : ‖pt1 x‖ ^ 2 = x ^ 2 := by
  rw [norm_pt1, sq_abs]

lemma inner_e0_pt1 (x : ℝ) : inner ℝ e0 (pt1 x) = x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [e0, pt1, dotProduct]

noncomputable def e1Equiv : E1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma e1Equiv_symm_apply (x : ℝ) : e1Equiv.symm x = pt1 x := by
  ext i
  fin_cases i
  rfl

lemma e1Equiv_mp : MeasurePreserving e1Equiv volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

lemma integral_e1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E1 → F) :
    (∫ ξ : E1, f ξ) = ∫ x : ℝ, f (pt1 x) := by
  have h := (e1Equiv_mp.symm).integral_comp' f
  simpa [e1Equiv_symm_apply] using h.symm

noncomputable def pt1CLM : ℝ →L[ℝ] E1 :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e0

lemma pt1CLM_apply (x : ℝ) : pt1CLM x = pt1 x := by
  ext i
  simp [pt1CLM, pt1, e0]

lemma pt1_eq_pt1CLM : pt1 = pt1CLM :=
  funext fun x => (pt1CLM_apply x).symm

lemma continuous_pt1 : Continuous pt1 := by
  rw [pt1_eq_pt1CLM]
  exact pt1CLM.continuous

lemma contDiff_pt1 : ContDiff ℝ ⊤ pt1 := by
  rw [pt1_eq_pt1CLM]
  exact pt1CLM.contDiff

lemma hasDerivAt_pt1 (x : ℝ) : HasDerivAt pt1 e0 x := by
  rw [pt1_eq_pt1CLM]
  simpa [pt1CLM] using pt1CLM.hasDerivAt

noncomputable def eta1 : ContDiffBump (0 : E1) :=
  ⟨1, 3 / 2, zero_lt_one, by norm_num⟩

lemma isBump_eta1 : OMA.S_mo_419683.IsBump (eta1 : E1 → ℝ) := by
  refine ⟨eta1.contDiff (n := (⊤ : ℕ∞)), fun ξ => ⟨eta1.nonneg, eta1.le_one⟩, ?_, ?_⟩
  · intro ξ hξ
    apply eta1.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hξ
  · rw [eta1.tsupport_eq]
    intro ξ hξ
    rw [Metric.mem_closedBall] at hξ
    rw [Metric.mem_ball]
    simp only [eta1] at hξ
    linarith

lemma eta1_pt1_zero_of_abs {x : ℝ} (hx : 3 / 2 ≤ |x|) : eta1 (pt1 x) = 0 := by
  apply eta1.zero_of_le_dist
  rw [dist_zero_right, norm_pt1]
  simpa [eta1] using hx

lemma eta1_pt1_eq_one_of_abs {x : ℝ} (hx : |x| ≤ 1) : eta1 (pt1 x) = 1 := by
  apply eta1.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_pt1]
  exact hx

lemma eta1_pt1_contDiff : ContDiff ℝ 1 (fun x : ℝ => eta1 (pt1 x)) :=
  (eta1.contDiff (n := 1)).comp (contDiff_pt1.of_le (by exact le_top))

lemma eta1_pt1_deriv_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, |deriv (fun t : ℝ => eta1 (pt1 t)) x| ≤ K := by
  have hd_cont : Continuous (deriv (fun t : ℝ => eta1 (pt1 t))) :=
    eta1_pt1_contDiff.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont.continuousOn
    (s := Set.Icc (-2 : ℝ) 2)
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  by_cases hx : |x| ≤ 2
  · have hx' : x ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [abs_le.mp hx], by linarith [abs_le.mp hx]⟩
    have h1 := hM x hx'
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  · have hgt : 2 < |x| := lt_of_not_ge hx
    have hev : (fun t : ℝ => eta1 (pt1 t)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_Ioi.preimage continuous_abs).mem_nhds hgt] with t ht
      change 2 < |t| at ht
      have hge : 3 / 2 ≤ |t| := by linarith
      exact eta1_pt1_zero_of_abs hge
    have hd0 : deriv (fun t : ℝ => eta1 (pt1 t)) x = 0 := by
      rw [hev.deriv_eq]
      exact (hasDerivAt_const x (0 : ℝ)).deriv
    rw [hd0, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

noncomputable def phiFun (w N u : ℝ) : ℝ :=
  eta1 (pt1 ((Real.pi / w + u) / N)) * (1 + (Real.pi / w + u) ^ 2) ^ (-(1 / 8 : ℝ))

lemma phiFun_nonneg (w N u : ℝ) : 0 ≤ phiFun w N u :=
  mul_nonneg eta1.nonneg (Real.rpow_nonneg (by positivity) _)

lemma phiFun_le_rpow (w N u : ℝ) :
    phiFun w N u ≤ (1 + (Real.pi / w + u) ^ 2) ^ (-(1 / 8 : ℝ)) := by
  unfold phiFun
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) eta1.le_one

lemma phiFun_eq_zero_of_abs {w N u : ℝ} (hN : 0 < N) (h : 2 * N ≤ |Real.pi / w + u|) :
    phiFun w N u = 0 := by
  unfold phiFun
  have h1 : 3 / 2 ≤ |(Real.pi / w + u) / N| := by
    rw [abs_div, abs_of_pos hN, le_div_iff₀ hN]
    linarith
  rw [eta1_pt1_zero_of_abs h1, zero_mul]

lemma phiFun_eq_rpow_of_abs {w N u : ℝ} (hN : 0 < N) (h : |Real.pi / w + u| ≤ N) :
    phiFun w N u = (1 + (Real.pi / w + u) ^ 2) ^ (-(1 / 8 : ℝ)) := by
  unfold phiFun
  have h1 : |(Real.pi / w + u) / N| ≤ 1 := by
    rw [abs_div, abs_of_pos hN, div_le_one hN]
    exact h
  rw [eta1_pt1_eq_one_of_abs h1, one_mul]

lemma hasDerivAt_rpow_inv8 (ξ₀ u : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + (ξ₀ + t) ^ 2) ^ (-(1 / 8 : ℝ)))
      (-(1 / 4 : ℝ) * (ξ₀ + u) * (1 + (ξ₀ + u) ^ 2) ^ (-(9 / 8 : ℝ))) u := by
  have hbase : HasDerivAt (fun t : ℝ => 1 + (ξ₀ + t) ^ 2) (2 * (ξ₀ + u)) u := by
    have h1 : HasDerivAt (fun t : ℝ => ξ₀ + t) 1 u := (hasDerivAt_id u).const_add ξ₀
    have h2 := h1.pow 2
    simpa using h2.const_add 1
  have hrp := hbase.rpow_const (p := -(1 / 8 : ℝ)) (Or.inl (by positivity))
  refine hrp.congr_deriv ?_
  have hexp : -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) := by norm_num
  rw [hexp]
  ring

lemma hasDerivAt_phiFun (w N u : ℝ) (_hN : N ≠ 0) :
    HasDerivAt (phiFun w N)
      ((N⁻¹ * deriv (fun t : ℝ => eta1 (pt1 t)) ((Real.pi / w + u) / N)) *
        (1 + (Real.pi / w + u) ^ 2) ^ (-(1 / 8 : ℝ)) +
        eta1 (pt1 ((Real.pi / w + u) / N)) *
          (-(1 / 4 : ℝ) * (Real.pi / w + u) * (1 + (Real.pi / w + u) ^ 2) ^ (-(9 / 8 : ℝ)))) u := by
  have h_lin : HasDerivAt (fun t : ℝ => (Real.pi / w + t) / N) (N⁻¹) u := by
    have h1 : HasDerivAt (fun t : ℝ => Real.pi / w + t) 1 u := (hasDerivAt_id u).const_add _
    simpa [div_eq_mul_inv] using h1.div_const N
  have h_eta_diff : DifferentiableAt ℝ (fun t : ℝ => eta1 (pt1 t)) ((Real.pi / w + u) / N) :=
    (eta1_pt1_contDiff.differentiable one_ne_zero) ((Real.pi / w + u) / N)
  have h_eta : HasDerivAt (fun t : ℝ => eta1 (pt1 ((Real.pi / w + t) / N)))
      (deriv (fun t : ℝ => eta1 (pt1 t)) ((Real.pi / w + u) / N) * N⁻¹) u := by
    simpa [Function.comp_def] using h_eta_diff.hasDerivAt.comp u h_lin
  have h_pow := hasDerivAt_rpow_inv8 (Real.pi / w) u
  have hmul := h_eta.mul h_pow
  refine hmul.congr_deriv ?_
  ring

lemma differentiableAt_phiFun (w N u : ℝ) (hN : N ≠ 0) : DifferentiableAt ℝ (phiFun w N) u :=
  (hasDerivAt_phiFun w N u hN).differentiableAt

lemma continuous_deriv_phiFun (w N : ℝ) (hN : N ≠ 0) : Continuous (deriv (phiFun w N)) := by
  have heq : deriv (phiFun w N) = fun u =>
      (N⁻¹ * deriv (fun t : ℝ => eta1 (pt1 t)) ((Real.pi / w + u) / N)) *
        (1 + (Real.pi / w + u) ^ 2) ^ (-(1 / 8 : ℝ)) +
        eta1 (pt1 ((Real.pi / w + u) / N)) *
          (-(1 / 4 : ℝ) * (Real.pi / w + u) * (1 + (Real.pi / w + u) ^ 2) ^ (-(9 / 8 : ℝ))) := by
    ext u
    exact (hasDerivAt_phiFun w N u hN).deriv
  rw [heq]
  have hd_eta : Continuous (deriv (fun t : ℝ => eta1 (pt1 t))) :=
    eta1_pt1_contDiff.continuous_deriv le_rfl
  have h_arg : Continuous (fun u : ℝ => (Real.pi / w + u) / N) :=
    (continuous_const.add continuous_id).div_const N
  have h_base : Continuous (fun u : ℝ => 1 + (Real.pi / w + u) ^ 2) := by continuity
  have h_pos : ∀ u : ℝ, 1 + (Real.pi / w + u) ^ 2 ≠ 0 := fun u => by positivity
  exact ((continuous_const.mul (hd_eta.comp h_arg)).mul
      (h_base.rpow continuous_const fun u => Or.inl (h_pos u))).add
    (((eta1.continuous.comp continuous_pt1).comp h_arg).mul
      ((continuous_const.mul (continuous_const.add continuous_id)).mul
        (h_base.rpow continuous_const fun u => Or.inl (h_pos u))))

lemma abs_deriv_rpow_inv8_integral_le (ξ₀ a b : ℝ) (hab : a ≤ b) :
    ∫ u in a..b, |-(1 / 4 : ℝ) * (ξ₀ + u) * (1 + (ξ₀ + u) ^ 2) ^ (-(9 / 8 : ℝ))| ≤ 2 := by
  let g : ℝ → ℝ := fun t => (1 + (ξ₀ + t) ^ 2) ^ (-(1 / 8 : ℝ))
  let gd : ℝ → ℝ := fun t => -(1 / 4 : ℝ) * (ξ₀ + t) * (1 + (ξ₀ + t) ^ 2) ^ (-(9 / 8 : ℝ))
  have hgd_cont : Continuous gd := by
    have hbase : Continuous fun t => 1 + (ξ₀ + t) ^ 2 := by continuity
    exact (continuous_const.mul (continuous_const.add continuous_id)).mul
      (hbase.rpow continuous_const fun t => Or.inl (by positivity))
  have h_cont : Continuous fun t => |gd t| := hgd_cont.abs
  have hg_range : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun t => by
    refine ⟨Real.rpow_nonneg (by positivity) _, ?_⟩
    dsimp [g]
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [sq_nonneg (ξ₀ + t)]) (by norm_num))
  by_cases hc : -ξ₀ ≤ a
  · have h_nonpos : ∀ t ∈ Set.uIcc a b, gd t ≤ 0 := fun t ht => by
      have ha : a ≤ t := (Set.uIcc_of_le hab ▸ ht).1
      have hpos : 0 ≤ ξ₀ + t := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hpos)
        (Real.rpow_nonneg (by positivity) _)
    have h_eq : ∫ u in a..b, |gd u| = ∫ u in a..b, (-gd u) :=
      intervalIntegral.integral_congr fun t ht => abs_of_nonpos (h_nonpos t ht)
    rw [h_eq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -g t) (f' := fun t => -gd t)
      (fun t _ => (hasDerivAt_rpow_inv8 ξ₀ t).neg) (hgd_cont.neg.intervalIntegrable a b)
    rw [hftc]
    linarith [hg_range a, hg_range b]
  · by_cases hd : b ≤ -ξ₀
    · have h_nonneg : ∀ t ∈ Set.uIcc a b, 0 ≤ gd t := fun t ht => by
        have hb : t ≤ b := (Set.uIcc_of_le hab ▸ ht).2
        have hneg : ξ₀ + t ≤ 0 := by linarith
        exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (by positivity) _)
      have h_eq : ∫ u in a..b, |gd u| = ∫ u in a..b, gd u :=
        intervalIntegral.integral_congr fun t ht => abs_of_nonneg (h_nonneg t ht)
      rw [h_eq]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g) (f' := gd) (fun t _ => hasDerivAt_rpow_inv8 ξ₀ t) (hgd_cont.intervalIntegrable a b)
      rw [hftc]
      linarith [hg_range a, hg_range b]
    · have ha_lt : a < -ξ₀ := lt_of_not_ge hc
      have hb_gt : -ξ₀ < b := lt_of_not_ge hd
      have h1_nonneg : ∀ t ∈ Set.uIcc a (-ξ₀), 0 ≤ gd t := fun t ht => by
        have ht2 : t ≤ -ξ₀ := (Set.uIcc_of_le ha_lt.le ▸ ht).2
        have hneg : ξ₀ + t ≤ 0 := by linarith
        exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (by positivity) _)
      have h2_nonpos : ∀ t ∈ Set.uIcc (-ξ₀) b, gd t ≤ 0 := fun t ht => by
        have ht1 : -ξ₀ ≤ t := (Set.uIcc_of_le hb_gt.le ▸ ht).1
        have hpos : 0 ≤ ξ₀ + t := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hpos)
          (Real.rpow_nonneg (by positivity) _)
      have h_split := (intervalIntegral.integral_add_adjacent_intervals
        (h_cont.intervalIntegrable (μ := volume) a (-ξ₀))
        (h_cont.intervalIntegrable (μ := volume) (-ξ₀) b)).symm
      rw [h_split]
      have hp1 : ∫ u in a..(-ξ₀), |gd u| = ∫ u in a..(-ξ₀), gd u :=
        intervalIntegral.integral_congr fun t ht => abs_of_nonneg (h1_nonneg t ht)
      have hp2 : ∫ u in (-ξ₀)..b, |gd u| = ∫ u in (-ξ₀)..b, (-gd u) :=
        intervalIntegral.integral_congr fun t ht => abs_of_nonpos (h2_nonpos t ht)
      rw [hp1, hp2]
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g) (f' := gd) (fun t _ => hasDerivAt_rpow_inv8 ξ₀ t) (hgd_cont.intervalIntegrable a (-ξ₀))
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -g t) (f' := fun t => -gd t)
        (fun t _ => (hasDerivAt_rpow_inv8 ξ₀ t).neg) (hgd_cont.neg.intervalIntegrable (-ξ₀) b)
      rw [hftc1, hftc2]
      linarith [hg_range a, hg_range b, hg_range (-ξ₀)]

lemma abs_deriv_phiFun_integral_le {w N a b K : ℝ} (hN : 0 < N) (hK : 0 < K)
    (hK_bd : ∀ t : ℝ, |deriv (fun y : ℝ => eta1 (pt1 y)) t| ≤ K)
    (ha_lo : -2 * N - Real.pi / w ≤ a) (hb_hi : b ≤ 2 * N - Real.pi / w) (hab : a ≤ b) :
    ∫ u in a..b, |deriv (phiFun w N) u| ≤ 4 * K + 2 := by
  let ξ₀ := Real.pi / w
  let gd : ℝ → ℝ := fun t => -(1 / 4 : ℝ) * (ξ₀ + t) * (1 + (ξ₀ + t) ^ 2) ^ (-(9 / 8 : ℝ))
  let t1 : ℝ → ℝ := fun u => N⁻¹ * K
  let t2 : ℝ → ℝ := fun u => |gd u|
  have hpt : ∀ u : ℝ, |deriv (phiFun w N) u| ≤ t1 u + t2 u := by
    intro u
    rw [(hasDerivAt_phiFun w N u hN.ne').deriv]
    have h_eta_abs : |eta1 (pt1 ((ξ₀ + u) / N))| ≤ 1 :=
      abs_le.mpr ⟨by linarith [eta1.nonneg (x := pt1 ((ξ₀ + u) / N))], eta1.le_one⟩
    have h_pow_abs : |(1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [sq_nonneg (ξ₀ + u)]) (by norm_num))
    have hb1 : |N⁻¹ * deriv (fun t : ℝ => eta1 (pt1 t)) ((ξ₀ + u) / N) *
        (1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ))| ≤ N⁻¹ * K := by
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hN]
      calc N⁻¹ * |deriv (fun t : ℝ => eta1 (pt1 t)) ((ξ₀ + u) / N)| * |(1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ))|
          ≤ N⁻¹ * K * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hK_bd _) (inv_nonneg.mpr hN.le))
              h_pow_abs (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hN.le) hK.le)
        _ = N⁻¹ * K := mul_one _
    have hb2 : |eta1 (pt1 ((ξ₀ + u) / N)) * gd u| ≤ |gd u| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) h_eta_abs
    exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  have hi_l : IntervalIntegrable (fun u => |deriv (phiFun w N) u|) volume a b :=
    (continuous_deriv_phiFun w N hN.ne').abs.intervalIntegrable a b
  have hi_t1 : IntervalIntegrable t1 volume a b := intervalIntegrable_const
  have hi_t2 : IntervalIntegrable t2 volume a b := by
    have h_cont : Continuous t2 := by
      refine Continuous.abs ?_
      have hbase : Continuous fun t => 1 + (ξ₀ + t) ^ 2 := by continuity
      exact (continuous_const.mul (continuous_const.add continuous_id)).mul
        (hbase.rpow continuous_const fun t => Or.inl (by positivity))
    exact h_cont.intervalIntegrable a b
  have hmono := intervalIntegral.integral_mono_on hab hi_l (hi_t1.add hi_t2) fun u _ => hpt u
  rw [intervalIntegral.integral_add hi_t1 hi_t2] at hmono
  have h_it1 : ∫ u in a..b, t1 u ≤ 4 * K := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : b - a ≤ 4 * N := by linarith
    calc (b - a) * (N⁻¹ * K) ≤ (4 * N) * (N⁻¹ * K) :=
          mul_le_mul_of_nonneg_right hlen (mul_nonneg (inv_nonneg.mpr hN.le) hK.le)
      _ = 4 * K := by field_simp
  have h_it2 : ∫ u in a..b, t2 u ≤ 2 := abs_deriv_rpow_inv8_integral_le ξ₀ a b hab
  linarith

noncomputable def reSubImCLM : ℂ →L[ℝ] ℝ := Complex.reCLM - Complex.imCLM

lemma reSubImCLM_apply (z : ℂ) : reSubImCLM z = z.re - z.im := rfl

lemma abs_reSubIm_le (z : ℂ) : |z.re - z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  have hsq : (z.re - z.im) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re + z.im)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

lemma reSubIm_exp_mul_real (θ r : ℝ) :
    reSubImCLM (Complex.exp (-Complex.I * ↑θ) * ↑r) = (Real.cos θ + Real.sin θ) * r := by
  rw [reSubImCLM_apply]
  have heq : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_neg, Real.sin_neg]
  ring

lemma A_lt_xi_div_100 {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1 / 100000) :
    Real.sqrt (Real.pi / (2 * w)) < (Real.pi / w) / 100 := by
  have hsq : Real.pi / (2 * w) < ((Real.pi / w) / 100) ^ 2 := by
    have hp : 3 < Real.pi := Real.pi_gt_three
    have h_lin : 10000 * w < 2 * Real.pi := by linarith
    rw [show ((Real.pi / w) / 100) ^ 2 = Real.pi ^ 2 / (10000 * w ^ 2) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : Real.pi * (10000 * w ^ 2) < Real.pi * (2 * Real.pi * w) := by
      have : 10000 * w ^ 2 < (2 * Real.pi) * w := by nlinarith
      exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
    linarith
  rw [Real.sqrt_lt' (by positivity)]
  exact hsq

lemma cos_add_sin_ge_one {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    1 ≤ Real.cos θ + Real.sin θ := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [Real.pi_pos]⟩
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hs1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma core_lower_bound {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1 / 100000) :
    let N := 10 / w
    let ξ₀ := Real.pi / w
    let A := Real.sqrt (Real.pi / (2 * w))
    (198 / 100 : ℝ) * A * ξ₀ ^ (-(1 / 4 : ℝ)) ≤
      reSubImCLM (∫ u in (-A)..A, Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) := by
  intro N ξ₀ A
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hξ_pos : 0 < ξ₀ := by dsimp [ξ₀]; positivity
  have hA_le : A ≤ ξ₀ / 100 := (A_lt_xi_div_100 hw0 hw1).le
  have hint : IntervalIntegrable
      (fun u : ℝ => Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) volume (-A) A := by
    refine Continuous.intervalIntegrable ?_ (-A) A
    have h_eta_cont : Continuous (fun u : ℝ => eta1 (pt1 ((ξ₀ + u) / N))) :=
      (eta1.continuous.comp continuous_pt1).comp ((continuous_const.add continuous_id).div_const N)
    have h_pow_cont : Continuous (fun u : ℝ => (1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ))) :=
      (by continuity : Continuous fun u : ℝ => 1 + (ξ₀ + u) ^ 2).rpow continuous_const
        fun u => Or.inl (by positivity)
    have h_phi_cont : Continuous (phiFun w N) := h_eta_cont.mul h_pow_cont
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_pow 2))))).mul (Complex.continuous_ofReal.comp h_phi_cont)
  rw [← reSubImCLM.intervalIntegral_comp_comm hint]
  have h_eq : ∫ u in (-A)..A, reSubImCLM (Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) =
      ∫ u in (-A)..A, (Real.cos (w * u ^ 2) + Real.sin (w * u ^ 2)) * phiFun w N u := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact reSubIm_exp_mul_real (w * u ^ 2) (phiFun w N u)
  rw [h_eq]
  have hpt : ∀ u ∈ Set.Icc (-A) A,
      (99 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ)) ≤
        (Real.cos (w * u ^ 2) + Real.sin (w * u ^ 2)) * phiFun w N u := by
    intro u ⟨hu1, hu2⟩
    have hu_abs : |u| ≤ A := abs_le.mpr ⟨hu1, hu2⟩
    have hwu2 : w * u ^ 2 ≤ Real.pi / 2 := by
      have h1 : u ^ 2 ≤ A ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
      have hA2 : A ^ 2 = Real.pi / (2 * w) := Real.sq_sqrt (by positivity)
      calc w * u ^ 2 ≤ w * A ^ 2 := mul_le_mul_of_nonneg_left h1 hw0.le
        _ = w * (Real.pi / (2 * w)) := by rw [hA2]
        _ = Real.pi / 2 := by field_simp
    have hcs : 1 ≤ Real.cos (w * u ^ 2) + Real.sin (w * u ^ 2) :=
      cos_add_sin_ge_one (mul_nonneg hw0.le (sq_nonneg u)) hwu2
    have h_sum_abs : |ξ₀ + u| ≤ N := by
      have h1 : |ξ₀ + u| ≤ (101 / 100 : ℝ) * ξ₀ := by
        rw [abs_le]
        constructor <;> linarith
      have h2 : (101 / 100 : ℝ) * ξ₀ ≤ N := by
        dsimp [ξ₀, N]
        have hp : Real.pi < 4 := Real.pi_lt_four
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) hw0.le
      exact h1.trans h2
    have hphi_eq : phiFun w N u = (1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ)) :=
      phiFun_eq_rpow_of_abs hN_pos h_sum_abs
    have h_quad : 1 + (ξ₀ + u) ^ 2 ≤ (103 / 100 : ℝ) * ξ₀ ^ 2 := by
      have h1 : ξ₀ + u ≤ (101 / 100 : ℝ) * ξ₀ := by linarith
      have h2 : 0 ≤ ξ₀ + u := by linarith
      have h3 : (ξ₀ + u) ^ 2 ≤ (10201 / 10000 : ℝ) * ξ₀ ^ 2 := by nlinarith
      have hξ_large : 10000 ≤ ξ₀ ^ 2 := by
        dsimp [ξ₀]
        have hp : 3 < Real.pi := Real.pi_gt_three
        have h100 : 100 ≤ Real.pi / w := by
          rw [le_div_iff₀ hw0]
          linarith
        nlinarith
      nlinarith
    have h_rpow1 : ((103 / 100 : ℝ) * ξ₀ ^ 2) ^ (-(1 / 8 : ℝ)) ≤ (1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h_quad (by norm_num)
    have h_split_pow : ((103 / 100 : ℝ) * ξ₀ ^ 2) ^ (-(1 / 8 : ℝ)) =
        (103 / 100 : ℝ) ^ (-(1 / 8 : ℝ)) * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg ξ₀), ← Real.rpow_natCast ξ₀ 2,
        ← Real.rpow_mul hξ_pos.le]
      norm_num
    have h_const : (99 / 100 : ℝ) ≤ (103 / 100 : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), le_inv_comm₀ (by positivity) (by positivity)]
      have h8 : ((103 / 100 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 ≤ (99 / 100 : ℝ)⁻¹ ^ 8 := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity)]
        norm_num
      have hpos1 : 0 ≤ (103 / 100 : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (by positivity) _
      exact (pow_le_pow_iff_left₀ hpos1 (by norm_num) (by norm_num : (8 : ℕ) ≠ 0)).mp h8
    have hphi_lb : (99 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ)) ≤ phiFun w N u := by
      rw [hphi_eq]
      calc (99 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))
          ≤ (103 / 100 : ℝ) ^ (-(1 / 8 : ℝ)) * ξ₀ ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right h_const (Real.rpow_nonneg hξ_pos.le _)
        _ = ((103 / 100 : ℝ) * ξ₀ ^ 2) ^ (-(1 / 8 : ℝ)) := h_split_pow.symm
        _ ≤ (1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ)) := h_rpow1
    calc (99 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))
        = 1 * ((99 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) := (one_mul _).symm
      _ ≤ (Real.cos (w * u ^ 2) + Real.sin (w * u ^ 2)) * phiFun w N u :=
          mul_le_mul hcs hphi_lb (mul_nonneg (by norm_num) (Real.rpow_nonneg hξ_pos.le _)) (by linarith)
  have hi_rhs : IntervalIntegrable (fun u => (Real.cos (w * u ^ 2) + Real.sin (w * u ^ 2)) * phiFun w N u)
      volume (-A) A := by
    have h_eta_cont : Continuous (fun u : ℝ => eta1 (pt1 ((ξ₀ + u) / N))) :=
      (eta1.continuous.comp continuous_pt1).comp ((continuous_const.add continuous_id).div_const N)
    have h_pow_cont : Continuous (fun u : ℝ => (1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ))) :=
      (by continuity : Continuous fun u : ℝ => 1 + (ξ₀ + u) ^ 2).rpow continuous_const
        fun u => Or.inl (by positivity)
    exact ((Real.continuous_cos.comp (continuous_const.mul (continuous_pow 2))).add
      (Real.continuous_sin.comp (continuous_const.mul (continuous_pow 2)))).mul
      (h_eta_cont.mul h_pow_cont) |>.intervalIntegrable (-A) A
  have hmono := intervalIntegral.integral_mono_on (by linarith : -A ≤ A)
    intervalIntegrable_const hi_rhs fun u hu => hpt u (Set.uIcc_of_le (by linarith : -A ≤ A) ▸ hu)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc (198 / 100 : ℝ) * A * ξ₀ ^ (-(1 / 4 : ℝ))
      = (A - -A) * ((99 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ ∫ u in (-A)..A, (Real.cos (w * u ^ 2) + Real.sin (w * u ^ 2)) * phiFun w N u := hmono

lemma ibp_oscillatory {w N a b : ℝ} (hw : 0 < w) (hN : N ≠ 0) (hab : a ≤ b)
    (h0 : ∀ u ∈ Set.Icc a b, u ≠ 0) :
    ∫ u in a..b, Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u) =
      Complex.exp (-Complex.I * ↑(w * b ^ 2)) * ↑(phiFun w N b) / (-2 * Complex.I * ↑(w * b)) -
      Complex.exp (-Complex.I * ↑(w * a ^ 2)) * ↑(phiFun w N a) / (-2 * Complex.I * ↑(w * a)) -
      ∫ u in a..b, Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
        (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I) := by
  let F : ℝ → ℂ := fun u => Complex.exp (-Complex.I * ↑(w * u ^ 2))
  let g : ℝ → ℝ := fun u => phiFun w N u / (2 * w * u)
  let H : ℝ → ℂ := fun u => F u * ↑(phiFun w N u) / (-2 * Complex.I * ↑(w * u))
  have hH_eq : ∀ u, H u = F u * ↑(g u) / (-Complex.I) := by
    intro u
    dsimp [H, g, F]
    push_cast
    ring
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt H
        (F u * ↑(phiFun w N u) +
          F u * (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)) u := by
    intro u hu
    have hu_ne : u ≠ 0 := h0 u (Set.uIcc_of_le hab ▸ hu)
    have hF : HasDerivAt F (-2 * Complex.I * ↑(w * u) * F u) u := by
      have hexp_arg : HasDerivAt (fun t : ℝ => -Complex.I * ((w * t ^ 2 : ℝ) : ℂ))
          (-Complex.I * ((2 * w * u : ℝ) : ℂ)) u := by
        have h1 : HasDerivAt (fun t : ℝ => w * t ^ 2) (2 * w * u) u := by
          simpa [mul_assoc] using ((hasDerivAt_pow 2 u).const_mul w).congr_deriv (by ring)
        simpa using h1.ofReal_comp.const_mul (-Complex.I)
      have h2 := hexp_arg.cexp
      refine h2.congr_deriv ?_
      dsimp [F]
      push_cast
      ring
    have hg : HasDerivAt g ((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2)) u := by
      have hphi : HasDerivAt (phiFun w N) (deriv (phiFun w N) u) u :=
        (differentiableAt_phiFun w N u hN).hasDerivAt
      have hden : HasDerivAt (fun t : ℝ => 2 * w * t) (2 * w) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * w)
      have hdiv := hphi.div hden (mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') hu_ne)
      refine hdiv.congr_deriv ?_
      field_simp [hw.ne', hu_ne]
    have hH_fun : H = fun t => F t * ↑(g t) / (-Complex.I) := funext hH_eq
    rw [hH_fun]
    have hprod := (hF.mul (hg.ofReal_comp)).div_const (-Complex.I)
    refine hprod.congr_deriv ?_
    dsimp [g]
    push_cast
    field_simp [Complex.I_ne_zero, hw.ne', hu_ne]
    ring
  have hcont_phi : Continuous (phiFun w N) :=
    continuous_iff_continuousAt.mpr fun x => (differentiableAt_phiFun w N x hN).continuousAt
  have hint_main : IntervalIntegrable (fun u => F u * ↑(phiFun w N u)) volume a b :=
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_pow 2))))).mul (Complex.continuous_ofReal.comp hcont_phi)).intervalIntegrable a b
  have hint_rem : IntervalIntegrable (fun u =>
      F u * (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)) volume a b := by
    have hcont_d := continuous_deriv_phiFun w N hN
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    have hu_ne : u ≠ 0 := h0 u (Set.uIcc_of_le hab ▸ hu)
    have hc1 : ContinuousAt F u :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_pow 2))))).continuousAt
    have hc2 : ContinuousAt (fun t => (deriv (phiFun w N) t * t - phiFun w N t) / (2 * w * t ^ 2)) u :=
      (((hcont_d.continuousAt.mul continuousAt_id).sub hcont_phi.continuousAt).div
        (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') (pow_ne_zero 2 hu_ne)))
    exact ((hc1.mul (Complex.continuous_ofReal.continuousAt.comp hc2)).div_const (-Complex.I)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_main.add hint_rem)
  rw [intervalIntegral.integral_add hint_main hint_rem] at hftc
  have h_sub : ∫ u in a..b, F u * ↑(phiFun w N u) = H b - H a -
      ∫ u in a..b, F u * (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I) := by
    linear_combination hftc
  exact h_sub

lemma ibp_far_tail_norm_bound {w a b K d : ℝ} (hw0 : 0 < w) (hK : 0 < K)
    (hK_bd : ∀ t : ℝ, |deriv (fun y : ℝ => eta1 (pt1 y)) t| ≤ K)
    (ha_lo : -2 * (10 / w) - Real.pi / w ≤ a) (hb_hi : b ≤ 2 * (10 / w) - Real.pi / w)
    (hab : a ≤ b) (hd : 0 < d) (habs : ∀ u ∈ Set.Icc a b, d ≤ |u|) :
    ‖∫ u in a..b, Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w (10 / w) u)‖ ≤
      (4 * K + 5) / (2 * w * d) := by
  let N := 10 / w
  let ξ₀ := Real.pi / w
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have h0_ne : ∀ u ∈ Set.Icc a b, u ≠ 0 := fun u hu => by
    have := habs u hu
    intro hu0
    rw [hu0, abs_zero] at this
    linarith
  have hibp := ibp_oscillatory hw0 hN_pos.ne' hab h0_ne
  rw [hibp]
  have hphi_abs_le_one : ∀ u : ℝ, |phiFun w N u| ≤ 1 := fun u => by
    rw [abs_of_nonneg (phiFun_nonneg w N u)]
    calc phiFun w N u ≤ (1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ)) := phiFun_le_rpow _ _ _
      _ ≤ 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [sq_nonneg (ξ₀ + u)]) (by norm_num))
  have h_bnd_le : ∀ u ∈ Set.Icc a b,
      ‖Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u) / (-2 * Complex.I * ↑(w * u))‖ ≤
        1 / (2 * w * d) := by
    intro u hu
    have hu_ne : u ≠ 0 := h0_ne u hu
    rw [norm_div, norm_mul]
    have hexp_norm : ‖Complex.exp (-Complex.I * ↑(w * u ^ 2))‖ = 1 := by
      have : -Complex.I * (↑(w * u ^ 2) : ℂ) = ↑(-(w * u ^ 2)) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hden_norm : ‖(-2 : ℂ) * Complex.I * ↑(w * u)‖ = 2 * w * |u| := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hw0]
      ring
    rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, hden_norm]
    calc |phiFun w N u| / (2 * w * |u|)
        ≤ 1 / (2 * w * |u|) := div_le_div_of_nonneg_right (hphi_abs_le_one u) (by positivity)
      _ ≤ 1 / (2 * w * d) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [habs u hu])
  have h_ha := h_bnd_le a ⟨le_rfl, hab⟩
  have h_hb := h_bnd_le b ⟨hab, le_rfl⟩
  have hint_maj : IntervalIntegrable
      (fun u => |deriv (phiFun w N) u| / (2 * w * d) + 1 / (2 * w * u ^ 2)) volume a b := by
    have h1 : IntervalIntegrable (fun u => |deriv (phiFun w N) u| / (2 * w * d)) volume a b :=
      ((continuous_deriv_phiFun w N hN_pos.ne').abs.div_const _).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun u => 1 / (2 * w * u ^ 2)) volume a b := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      have hu_ne : u ≠ 0 := h0_ne u (Set.uIcc_of_le hab ▸ hu)
      exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (by positivity : 2 * w * u ^ 2 ≠ 0)).continuousWithinAt
    exact h1.add h2
  have hrem_norm : ‖∫ u in a..b, Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
      (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)‖ ≤
      (4 * K + 3) / (2 * w * d) := by
    have hnb : ‖∫ u in a..b, Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
        (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)‖ ≤
        ∫ u in a..b, |deriv (phiFun w N) u| / (2 * w * d) + 1 / (2 * w * u ^ 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hint_maj
      filter_upwards with u hu
      have hu_cc : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2⟩
      have hu_ne : u ≠ 0 := h0_ne u hu_cc
      have hu_d : d ≤ |u| := habs u hu_cc
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, div_one]
      have hexp_norm : ‖Complex.exp (-Complex.I * ↑(w * u ^ 2))‖ = 1 := by
        have : -Complex.I * (↑(w * u ^ 2) : ℂ) = ↑(-(w * u ^ 2)) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < 2 * w * u ^ 2)]
      have h_split_num : |deriv (phiFun w N) u * u - phiFun w N u| ≤
          |deriv (phiFun w N) u| * |u| + 1 := by
        calc |deriv (phiFun w N) u * u - phiFun w N u|
            ≤ |deriv (phiFun w N) u * u| + |phiFun w N u| := abs_sub _ _
          _ = |deriv (phiFun w N) u| * |u| + |phiFun w N u| := by rw [abs_mul]
          _ ≤ |deriv (phiFun w N) u| * |u| + 1 := add_le_add le_rfl (hphi_abs_le_one u)
      have hdiv_le : (|deriv (phiFun w N) u| * |u| + 1) / (2 * w * u ^ 2) ≤
          |deriv (phiFun w N) u| / (2 * w * d) + 1 / (2 * w * u ^ 2) := by
        rw [add_div]
        refine add_le_add ?_ le_rfl
        have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        have heq_t : |deriv (phiFun w N) u| * |u| / (2 * w * u ^ 2) =
            |deriv (phiFun w N) u| / (2 * w * |u|) := by
          rw [hsq]
          field_simp [abs_ne_zero.mpr hu_ne]
        rw [heq_t]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
      exact (div_le_div_of_nonneg_right h_split_num (by positivity)).trans hdiv_le
    have hi_d : ∫ u in a..b, |deriv (phiFun w N) u| / (2 * w * d) ≤ (4 * K + 2) / (2 * w * d) := by
      rw [intervalIntegral.integral_div]
      exact div_le_div_of_nonneg_right
        (abs_deriv_phiFun_integral_le hN_pos hK hK_bd ha_lo hb_hi hab) (by positivity)
    have hi_u2 : ∫ u in a..b, 1 / (2 * w * u ^ 2) ≤ 1 / (2 * w * d) := by
      have hd_u2 : ∀ u ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ => -(2 * w * t)⁻¹) (1 / (2 * w * u ^ 2)) u := by
        intro u hu
        have hu_ne : u ≠ 0 := h0_ne u (Set.uIcc_of_le hab ▸ hu)
        have hden : HasDerivAt (fun t : ℝ => 2 * w * t) (2 * w) u := by
          simpa using (hasDerivAt_id u).const_mul (2 * w)
        refine (hden.inv (by positivity : 2 * w * u ≠ 0)).neg.congr_deriv ?_
        field_simp [hw0.ne', hu_ne]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_u2 (by
        refine ContinuousOn.intervalIntegrable fun u hu => ?_
        have hu_ne : u ≠ 0 := h0_ne u (Set.uIcc_of_le hab ▸ hu)
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (by positivity : 2 * w * u ^ 2 ≠ 0)).continuousWithinAt)
      rw [hftc]
      simp only [← one_div]
      have habs_sign : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
        rcases lt_or_gt_of_ne (h0_ne a ⟨le_rfl, hab⟩) with ha_neg | ha_pos
        · right
          refine ⟨ha_neg, ?_⟩
          by_contra hb_ge
          push_neg at hb_ge
          exact h0_ne 0 ⟨ha_neg.le, hb_ge⟩ rfl
        · left
          exact ⟨ha_pos, lt_of_lt_of_le ha_pos hab⟩
      rcases habs_sign with ⟨ha_pos, hb_pos⟩ | ⟨ha_neg, hb_neg⟩
      · have ha_d : d ≤ a := by
          have := habs a ⟨le_rfl, hab⟩
          rwa [abs_of_pos ha_pos] at this
        have h1 : 1 / (2 * w * a) ≤ 1 / (2 * w * d) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        have h2 : 0 ≤ 1 / (2 * w * b) := by positivity
        linarith
      · have hb_d : d ≤ -b := by
          have := habs b ⟨hab, le_rfl⟩
          rwa [abs_of_neg hb_neg] at this
        have h1 : -(1 / (2 * w * b)) ≤ 1 / (2 * w * d) := by
          rw [show -(1 / (2 * w * b)) = 1 / (2 * w * (-b)) by ring]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        have h2 : 1 / (2 * w * a) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (by norm_num) (by nlinarith)
        linarith
    rw [intervalIntegral.integral_add
      (((continuous_deriv_phiFun w N hN_pos.ne').abs.div_const _).intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable fun u hu => by
        have hu_ne : u ≠ 0 := h0_ne u (Set.uIcc_of_le hab ▸ hu)
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (by positivity : 2 * w * u ^ 2 ≠ 0)).continuousWithinAt)] at hnb
    exact (hnb.trans (add_le_add hi_d hi_u2)).trans_eq (by ring)
  have htri1 := norm_sub_le
    (Complex.exp (-Complex.I * ↑(w * b ^ 2)) * ↑(phiFun w N b) / (-2 * Complex.I * ↑(w * b)) -
     Complex.exp (-Complex.I * ↑(w * a ^ 2)) * ↑(phiFun w N a) / (-2 * Complex.I * ↑(w * a)))
    (∫ u in a..b, Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
      (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I))
  have htri2 := norm_sub_le
    (Complex.exp (-Complex.I * ↑(w * b ^ 2)) * ↑(phiFun w N b) / (-2 * Complex.I * ↑(w * b)))
    (Complex.exp (-Complex.I * ↑(w * a ^ 2)) * ↑(phiFun w N a) / (-2 * Complex.I * ↑(w * a)))
  calc ‖Complex.exp (-Complex.I * ↑(w * b ^ 2)) * ↑(phiFun w N b) / (-2 * Complex.I * ↑(w * b)) -
        Complex.exp (-Complex.I * ↑(w * a ^ 2)) * ↑(phiFun w N a) / (-2 * Complex.I * ↑(w * a)) -
      ∫ u in a..b, Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
        (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)‖
      ≤ ‖Complex.exp (-Complex.I * ↑(w * b ^ 2)) * ↑(phiFun w N b) / (-2 * Complex.I * ↑(w * b)) -
          Complex.exp (-Complex.I * ↑(w * a ^ 2)) * ↑(phiFun w N a) / (-2 * Complex.I * ↑(w * a))‖ +
        ‖∫ u in a..b, Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
          (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)‖ := htri1
    _ ≤ 1 / (2 * w * d) + 1 / (2 * w * d) + (4 * K + 3) / (2 * w * d) := by linarith
    _ = (4 * K + 5) / (2 * w * d) := by ring

lemma right_tail_bound {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1 / 100000)
    {K : ℝ} (hK : 0 < K) (hK_bd : ∀ t : ℝ, |deriv (fun y : ℝ => eta1 (pt1 y)) t| ≤ K) :
    let N := 10 / w
    let ξ₀ := Real.pi / w
    let A := Real.sqrt (Real.pi / (2 * w))
    |reSubImCLM (∫ u in A..(2 * N - ξ₀), Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u))| ≤
      ((1 + Real.sqrt 2) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) + Real.sqrt 2 * ((4 * K + 6) / 12) := by
  intro N ξ₀ A
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hξ_pos : 0 < ξ₀ := by dsimp [ξ₀]; positivity
  have hA_le : A ≤ ξ₀ / 100 := (A_lt_xi_div_100 hw0 hw1).le
  have hA_lt_mid : A < N - ξ₀ := by
    have h1 : ξ₀ / 100 < 1 / w := by
      rw [show ξ₀ / 100 = (Real.pi / 100) / w by dsimp [ξ₀]; ring]
      exact div_lt_div_of_pos_right (by linarith [Real.pi_lt_four]) hw0
    have h2 : 6 / w < N - ξ₀ := by
      dsimp [N, ξ₀]
      rw [← sub_div]
      exact div_lt_div_of_pos_right (by linarith [Real.pi_lt_four]) hw0
    have h3 : (1 : ℝ) / w < 6 / w := div_lt_div_of_pos_right (by norm_num) hw0
    linarith [hA_le]
  have hmid_lt_hi : N - ξ₀ < 2 * N - ξ₀ := by linarith
  have hmid_lb : 6 / w ≤ N - ξ₀ := by
    have hp : Real.pi < 4 := Real.pi_lt_four
    dsimp [N, ξ₀]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hw0.le
  have hcont_integrand : Continuous (fun u : ℝ => Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_pow 2))))).mul
      (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x =>
        (differentiableAt_phiFun w N x hN_pos.ne').continuousAt))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_integrand.intervalIntegrable (μ := volume) A (N - ξ₀))
    (hcont_integrand.intervalIntegrable (μ := volume) (N - ξ₀) (2 * N - ξ₀))).symm
  rw [hsplit, map_add]
  have hibp1 := ibp_oscillatory hw0 hN_pos.ne' hA_lt_mid.le fun u hu => by linarith [hu.1]
  have h_expA : Complex.exp (-Complex.I * ↑(w * A ^ 2)) = -Complex.I := by
    have hA2 : w * A ^ 2 = Real.pi / 2 := by
      dsimp [A]; rw [Real.sq_sqrt (by positivity)]; field_simp
    rw [hA2]
    have : -Complex.I * ↑(Real.pi / 2) = ↑(-(Real.pi / 2)) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hHA_val : Complex.exp (-Complex.I * ↑(w * A ^ 2)) * ↑(phiFun w N A) / (-2 * Complex.I * ↑(w * A)) =
      ↑(phiFun w N A / (2 * w * A)) := by
    rw [h_expA]; push_cast; field_simp [Complex.I_ne_zero, hw0.ne', hA_pos.ne']
  have h_deriv_nonpos1 : ∀ u ∈ Set.Icc A (N - ξ₀), deriv (phiFun w N) u ≤ 0 := by
    intro u ⟨hu1, hu2⟩
    by_cases hu2' : u < N - ξ₀
    · have hev' : phiFun w N =ᶠ[𝓝 u] fun t => (1 + (ξ₀ + t) ^ 2) ^ (-(1 / 8 : ℝ)) := by
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨(by linarith : -ξ₀ < u), hu2'⟩)] with t ⟨ht1, ht2⟩
        exact phiFun_eq_rpow_of_abs hN_pos (abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [hev'.deriv_eq, (hasDerivAt_rpow_inv8 ξ₀ u).deriv]
      have hpos_sum : 0 ≤ ξ₀ + u := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hpos_sum)
        (Real.rpow_nonneg (by positivity) _)
    · have hu_eq : u = N - ξ₀ := le_antisymm hu2 (le_of_not_gt hu2')
      subst hu_eq
      have h_eta_max : IsLocalMax (fun t : ℝ => eta1 (pt1 t)) 1 := by
        filter_upwards with t
        exact eta1.le_one.trans (eta1_pt1_eq_one_of_abs (by norm_num)).ge
      have hd_eta_1 : deriv (fun t : ℝ => eta1 (pt1 t)) 1 = 0 := h_eta_max.deriv_eq_zero
      have hd_val := (hasDerivAt_phiFun w N (N - ξ₀) hN_pos.ne').deriv
      have h1_arg : (ξ₀ + (N - ξ₀)) / N = 1 := by rw [add_sub_cancel, div_self hN_pos.ne']
      rw [h1_arg, hd_eta_1, mul_zero, zero_mul, zero_add] at hd_val
      have he1 : eta1 (pt1 1) = 1 := eta1_pt1_eq_one_of_abs (by norm_num)
      rw [hd_val, he1, one_mul]
      have hpos_sum : 0 ≤ ξ₀ + (N - ξ₀) := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hpos_sum)
        (Real.rpow_nonneg (by positivity) _)
  have hrem1_norm : ‖∫ u in A..(N - ξ₀), Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
      (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)‖ ≤
      phiFun w N A / (2 * w * A) := by
    have hcont_phi : Continuous (phiFun w N) :=
      continuous_iff_continuousAt.mpr fun x => (differentiableAt_phiFun w N x hN_pos.ne').continuousAt
    have hint_abs : IntervalIntegrable (fun u => -(deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2))
        volume A (N - ξ₀) := by
      have hc : ContinuousOn (fun u => -(deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2))
          (Set.uIcc A (N - ξ₀)) := by
        intro u hu
        have hu_pos : 0 < u := by linarith [(Set.uIcc_of_le hA_lt_mid.le ▸ hu).1]
        exact ((((continuous_deriv_phiFun w N hN_pos.ne').continuousAt.mul continuousAt_id).sub
          hcont_phi.continuousAt).neg.div
          (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity : 2 * w * u ^ 2 ≠ 0)).continuousWithinAt
      exact hc.intervalIntegrable
    have hnb : ‖∫ u in A..(N - ξ₀), Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
        (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)‖ ≤
        ∫ u in A..(N - ξ₀), (-(deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hA_lt_mid.le ?_ hint_abs
      filter_upwards with u hu
      have hu_cc : u ∈ Set.Icc A (N - ξ₀) := ⟨hu.1.le, hu.2⟩
      have hu_pos : 0 < u := by linarith [hu.1]
      have h_num_nonpos : deriv (phiFun w N) u * u - phiFun w N u ≤ 0 := by
        nlinarith [h_deriv_nonpos1 u hu_cc, phiFun_nonneg w N u]
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, div_one]
      have hexp_norm : ‖Complex.exp (-Complex.I * ↑(w * u ^ 2))‖ = 1 := by
        have : -Complex.I * (↑(w * u ^ 2) : ℂ) = ↑(-(w * u ^ 2)) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < 2 * w * u ^ 2), abs_of_nonpos h_num_nonpos]
    have hftc_rem : ∫ u in A..(N - ξ₀), (-(deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2)) =
        phiFun w N A / (2 * w * A) - phiFun w N (N - ξ₀) / (2 * w * (N - ξ₀)) := by
      have hd : ∀ u ∈ Set.uIcc A (N - ξ₀),
          HasDerivAt (fun t => -(phiFun w N t / (2 * w * t)))
            (-(deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2)) u := by
        intro u hu
        have hu_pos : 0 < u := by linarith [(Set.uIcc_of_le hA_lt_mid.le ▸ hu).1]
        have hphi : HasDerivAt (phiFun w N) (deriv (phiFun w N) u) u :=
          (differentiableAt_phiFun w N u hN_pos.ne').hasDerivAt
        have hden : HasDerivAt (fun t : ℝ => 2 * w * t) (2 * w) u := by
          simpa using (hasDerivAt_id u).const_mul (2 * w)
        refine (hphi.div hden (by positivity : 2 * w * u ≠ 0)).neg.congr_deriv ?_
        field_simp [hw0.ne', hu_pos.ne']
      have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_abs
      rw [hev]
      ring
    rw [hftc_rem] at hnb
    have hnonneg : 0 ≤ phiFun w N (N - ξ₀) / (2 * w * (N - ξ₀)) :=
      div_nonneg (phiFun_nonneg w N _) (mul_nonneg (by positivity) (by linarith))
    linarith
  have hphiA_le : phiFun w N A ≤ ξ₀ ^ (-(1 / 4 : ℝ)) := by
    have h1 : phiFun w N A ≤ (1 + (ξ₀ + A) ^ 2) ^ (-(1 / 8 : ℝ)) := phiFun_le_rpow w N A
    have h2 : ξ₀ ^ 2 ≤ 1 + (ξ₀ + A) ^ 2 := by nlinarith
    have h3 : (1 + (ξ₀ + A) ^ 2) ^ (-(1 / 8 : ℝ)) ≤ (ξ₀ ^ 2) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hξ_pos) h2 (by norm_num)
    have h4 : (ξ₀ ^ 2) ^ (-(1 / 8 : ℝ)) = ξ₀ ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast ξ₀ 2, ← Real.rpow_mul hξ_pos.le]; norm_num
    linarith
  have hA_pi : 1 / (2 * w * A) = A / Real.pi := by
    have hA2 : A ^ 2 = Real.pi / (2 * w) := Real.sq_sqrt (by positivity)
    calc 1 / (2 * w * A) = A / (2 * w * A ^ 2) := by field_simp [hA_pos.ne']
      _ = A / (2 * w * (Real.pi / (2 * w))) := by rw [hA2]
      _ = A / Real.pi := by field_simp [hw0.ne', Real.pi_ne_zero]
  have h_part1 : |reSubImCLM (∫ u in A..(N - ξ₀),
      Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u))| ≤
      ((1 + Real.sqrt 2) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) + Real.sqrt 2 / 12 := by
    rw [hibp1, map_sub, map_sub]
    have hb1 : |reSubImCLM (Complex.exp (-Complex.I * ↑(w * (N - ξ₀) ^ 2)) *
        ↑(phiFun w N (N - ξ₀)) / (-2 * Complex.I * ↑(w * (N - ξ₀))))| ≤ Real.sqrt 2 / 12 := by
      have hn : ‖Complex.exp (-Complex.I * ↑(w * (N - ξ₀) ^ 2)) *
          ↑(phiFun w N (N - ξ₀)) / (-2 * Complex.I * ↑(w * (N - ξ₀)))‖ ≤ 1 / 12 := by
        rw [norm_div, norm_mul]
        have hexp_norm : ‖Complex.exp (-Complex.I * ↑(w * (N - ξ₀) ^ 2))‖ = 1 := by
          have : -Complex.I * (↑(w * (N - ξ₀) ^ 2) : ℂ) = ↑(-(w * (N - ξ₀) ^ 2)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have hphi1 : |phiFun w N (N - ξ₀)| ≤ 1 := by
          rw [abs_of_nonneg (phiFun_nonneg w N _)]
          calc phiFun w N (N - ξ₀) ≤ (1 + (ξ₀ + (N - ξ₀)) ^ 2) ^ (-(1 / 8 : ℝ)) := phiFun_le_rpow _ _ _
            _ ≤ 1 := by
                rw [Real.rpow_neg (by positivity)]
                exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [sq_nonneg (ξ₀ + (N - ξ₀))]) (by norm_num))
        have hden_norm : ‖(-2 : ℂ) * Complex.I * ↑(w * (N - ξ₀))‖ = 2 * (w * (N - ξ₀)) := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hw0 (by linarith))]
        rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, hden_norm]
        have h_den_lb : 12 ≤ 2 * (w * (N - ξ₀)) := by
          calc (12 : ℝ) = 2 * (w * (6 / w)) := by field_simp [hw0.ne']; norm_num
            _ ≤ 2 * (w * (N - ξ₀)) := by nlinarith
        calc |phiFun w N (N - ξ₀)| / (2 * (w * (N - ξ₀)))
            ≤ 1 / (2 * (w * (N - ξ₀))) := div_le_div_of_nonneg_right hphi1 (by positivity)
          _ ≤ 1 / 12 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_den_lb
      exact (abs_reSubIm_le _).trans (by nlinarith [Real.sqrt_nonneg 2])
    have hb2 : |reSubImCLM (Complex.exp (-Complex.I * ↑(w * A ^ 2)) * ↑(phiFun w N A) /
        (-2 * Complex.I * ↑(w * A)))| ≤ (1 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      rw [hHA_val, reSubImCLM_apply]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      rw [abs_of_nonneg (div_nonneg (phiFun_nonneg w N A) (by positivity))]
      calc phiFun w N A / (2 * w * A)
          = phiFun w N A * (1 / (2 * w * A)) := by ring
        _ = phiFun w N A * (A / Real.pi) := by rw [hA_pi]
        _ ≤ ξ₀ ^ (-(1 / 4 : ℝ)) * (A / Real.pi) :=
            mul_le_mul_of_nonneg_right hphiA_le (by positivity)
        _ = (1 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by ring
    have hb3 : |reSubImCLM (∫ u in A..(N - ξ₀), Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
        (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I))| ≤
        (Real.sqrt 2 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      refine (abs_reSubIm_le _).trans ?_
      have h1 : phiFun w N A / (2 * w * A) ≤ (1 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, show (2 * w * A)⁻¹ = 1 / (2 * w * A) from (one_div _).symm, hA_pi]
        calc phiFun w N A * (A / Real.pi) ≤ ξ₀ ^ (-(1 / 4 : ℝ)) * (A / Real.pi) :=
              mul_le_mul_of_nonneg_right hphiA_le (by positivity)
          _ = (1 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by ring
      calc Real.sqrt 2 * ‖∫ u in A..(N - ξ₀), _‖
          ≤ Real.sqrt 2 * (phiFun w N A / (2 * w * A)) :=
            mul_le_mul_of_nonneg_left hrem1_norm (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt 2 * ((1 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = (Real.sqrt 2 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by ring
    have h_sum_eq : ((1 + Real.sqrt 2) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) =
        (1 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) + (Real.sqrt 2 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      ring
    have h_tr1 := abs_sub
      (reSubImCLM (Complex.exp (-Complex.I * ↑(w * (N - ξ₀) ^ 2)) * ↑(phiFun w N (N - ξ₀)) /
        (-2 * Complex.I * ↑(w * (N - ξ₀)))) -
       reSubImCLM (Complex.exp (-Complex.I * ↑(w * A ^ 2)) * ↑(phiFun w N A) / (-2 * Complex.I * ↑(w * A))))
      (reSubImCLM (∫ u in A..(N - ξ₀), Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
        (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)))
    have h_tr2 := abs_sub
      (reSubImCLM (Complex.exp (-Complex.I * ↑(w * (N - ξ₀) ^ 2)) * ↑(phiFun w N (N - ξ₀)) /
        (-2 * Complex.I * ↑(w * (N - ξ₀)))))
      (reSubImCLM (Complex.exp (-Complex.I * ↑(w * A ^ 2)) * ↑(phiFun w N A) / (-2 * Complex.I * ↑(w * A))))
    linarith [hb1, hb2, hb3, h_sum_eq, h_tr1, h_tr2]
  have h_part2 : |reSubImCLM (∫ u in (N - ξ₀)..(2 * N - ξ₀),
      Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u))| ≤ Real.sqrt 2 * ((4 * K + 5) / 12) := by
    have hfar := ibp_far_tail_norm_bound hw0 hK hK_bd (by linarith) le_rfl hmid_lt_hi.le
      (by positivity : 0 < 6 / w) (fun u hu => by
        have hpos : 0 < u := by
          have : 0 < 6 / w := by positivity
          linarith [hu.1, hmid_lb]
        rw [abs_of_pos hpos]
        exact hmid_lb.trans hu.1)
    have hden_eq : 2 * w * (6 / w) = 12 := by field_simp [hw0.ne']; norm_num
    rw [hden_eq] at hfar
    exact (abs_reSubIm_le _).trans (mul_le_mul_of_nonneg_left hfar (Real.sqrt_nonneg _))
  calc |reSubImCLM (∫ u in A..(N - ξ₀), _) + reSubImCLM (∫ u in (N - ξ₀)..(2 * N - ξ₀), _)|
      ≤ |reSubImCLM (∫ u in A..(N - ξ₀), _)| + |reSubImCLM (∫ u in (N - ξ₀)..(2 * N - ξ₀), _)| :=
        abs_add_le _ _
    _ ≤ (((1 + Real.sqrt 2) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) + Real.sqrt 2 / 12) +
          Real.sqrt 2 * ((4 * K + 5) / 12) := add_le_add h_part1 h_part2
    _ = ((1 + Real.sqrt 2) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) + Real.sqrt 2 * ((4 * K + 6) / 12) := by
        ring

lemma left_tail_bound {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1 / 100000)
    {K : ℝ} (hK : 0 < K) (hK_bd : ∀ t : ℝ, |deriv (fun y : ℝ => eta1 (pt1 y)) t| ≤ K) :
    let N := 10 / w
    let ξ₀ := Real.pi / w
    let A := Real.sqrt (Real.pi / (2 * w))
    |reSubImCLM (∫ u in (-2 * N - ξ₀)..(-A), Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u))| ≤
      ((101 / 100 + Real.sqrt 2 * (103 / 100)) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) +
        Real.sqrt 2 * (50 * (4 * K + 7)) := by
  intro N ξ₀ A
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hξ_pos : 0 < ξ₀ := by dsimp [ξ₀]; positivity
  have hA_le : A ≤ ξ₀ / 100 := (A_lt_xi_div_100 hw0 hw1).le
  have hA_lt_mid : A < ξ₀ / 100 := A_lt_xi_div_100 hw0 hw1
  have h_mid_le_A : -ξ₀ / 100 < -A := by linarith
  have h_lo_lt_mid : -2 * N - ξ₀ < -ξ₀ / 100 := by
    have : 0 < 2 * N := by positivity
    linarith
  have hcont_integrand : Continuous (fun u : ℝ => Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_pow 2))))).mul
      (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x =>
        (differentiableAt_phiFun w N x hN_pos.ne').continuousAt))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_integrand.intervalIntegrable (μ := volume) (-2 * N - ξ₀) (-ξ₀ / 100))
    (hcont_integrand.intervalIntegrable (μ := volume) (-ξ₀ / 100) (-A))).symm
  rw [hsplit, map_add]
  -- Part 1: [-2N - ξ₀, -ξ₀/100]
  have h_part1 : |reSubImCLM (∫ u in (-2 * N - ξ₀)..(-ξ₀ / 100),
      Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u))| ≤
      Real.sqrt 2 * (50 * (4 * K + 5)) := by
    have hfar := ibp_far_tail_norm_bound hw0 hK hK_bd le_rfl (by
      have h1 : -ξ₀ / 100 < 0 := by linarith
      have h2 : 0 < 2 * (10 / w) - Real.pi / w := by
        have hp : Real.pi < 4 := Real.pi_lt_four
        rw [show 2 * (10 / w) - Real.pi / w = (20 - Real.pi) / w by ring]
        exact div_pos (by linarith) hw0
      linarith) h_lo_lt_mid.le
      (by positivity : 0 < ξ₀ / 100) (fun u hu => by
        have hneg : u ≤ -ξ₀ / 100 := hu.2
        have hu0 : u ≤ 0 := by linarith
        rw [abs_of_nonpos hu0]
        linarith)
    have h_den_lb : (1 / 50 : ℝ) ≤ 2 * w * (ξ₀ / 100) := by
      dsimp [ξ₀]
      have hp : 3 < Real.pi := Real.pi_gt_three
      have heq : 2 * w * (Real.pi / w / 100) = Real.pi / 50 := by field_simp [hw0.ne']; norm_num
      rw [heq]
      linarith
    have hfar2 : (4 * K + 5) / (2 * w * (ξ₀ / 100)) ≤ 50 * (4 * K + 5) := by
      calc (4 * K + 5) / (2 * w * (ξ₀ / 100))
          ≤ (4 * K + 5) / (1 / 50) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h_den_lb
        _ = 50 * (4 * K + 5) := by ring
    exact (abs_reSubIm_le _).trans (mul_le_mul_of_nonneg_left (hfar.trans hfar2) (Real.sqrt_nonneg _))
  -- Part 2: [-ξ₀ / 100, -A]
  have hibp2 := ibp_oscillatory hw0 hN_pos.ne' h_mid_le_A.le fun u hu => by linarith [hu.2]
  have h_sum_abs_left : ∀ u ∈ Set.Icc (-ξ₀ / 100) (-A), |ξ₀ + u| ≤ N := fun u hu => by
    have h1 : 0 ≤ ξ₀ + u := by linarith [hu.1]
    have h2 : ξ₀ + u ≤ ξ₀ := by linarith [hu.2]
    have h3 : ξ₀ ≤ N := by
      dsimp [ξ₀, N]
      have hp : Real.pi < 4 := Real.pi_lt_four
      exact div_le_div_of_nonneg_right (by linarith) hw0.le
    rw [abs_of_nonneg h1]
    linarith
  have h_deriv_nonpos2 : ∀ u ∈ Set.Icc (-ξ₀ / 100) (-A), deriv (phiFun w N) u ≤ 0 := by
    intro u hu
    have hev : phiFun w N =ᶠ[𝓝 u] fun t => (1 + (ξ₀ + t) ^ 2) ^ (-(1 / 8 : ℝ)) := by
      have h1 : 0 < ξ₀ + u := by linarith [hu.1]
      have h2 : ξ₀ + u < N := by
        have hp : Real.pi < 4 := Real.pi_lt_four
        have hξN : ξ₀ < N := div_lt_div_of_pos_right (by linarith) hw0
        linarith [hu.2]
      filter_upwards [(isOpen_Ioo.mem_nhds ⟨(by linarith : -ξ₀ < u), (by linarith : u < N - ξ₀)⟩)] with t ht
      exact phiFun_eq_rpow_of_abs hN_pos (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [hev.deriv_eq, (hasDerivAt_rpow_inv8 ξ₀ u).deriv]
    have hpos_sum : 0 ≤ ξ₀ + u := by linarith [hu.1]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hpos_sum)
      (Real.rpow_nonneg (by positivity) _)
  have h_exp_negA : Complex.exp (-Complex.I * ↑(w * (-A) ^ 2)) = -Complex.I := by
    have hA2 : w * (-A) ^ 2 = Real.pi / 2 := by
      dsimp [A]; rw [neg_sq, Real.sq_sqrt (by positivity)]; field_simp
    rw [hA2]
    have : -Complex.I * ↑(Real.pi / 2) = ↑(-(Real.pi / 2)) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hH_negA_val : Complex.exp (-Complex.I * ↑(w * (-A) ^ 2)) * ↑(phiFun w N (-A)) /
      (-2 * Complex.I * ↑(w * (-A))) = ↑(-(phiFun w N (-A) / (2 * w * A))) := by
    rw [h_exp_negA]; push_cast; field_simp [Complex.I_ne_zero, hw0.ne', hA_pos.ne']
  have hphi_left_ub : ∀ u ∈ Set.Icc (-ξ₀ / 100) (-A),
      phiFun w N u ≤ (101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ)) := by
    intro u hu
    have h_eq := phiFun_eq_rpow_of_abs hN_pos (h_sum_abs_left u hu)
    rw [h_eq]
    have hsum_lb : (99 / 100 : ℝ) * ξ₀ ≤ ξ₀ + u := by linarith [hu.1]
    have hquad : ((99 / 100 : ℝ) * ξ₀) ^ 2 ≤ 1 + (ξ₀ + u) ^ 2 := by
      have : ((99 / 100 : ℝ) * ξ₀) ^ 2 ≤ (ξ₀ + u) ^ 2 := by nlinarith
      linarith
    have h_rp := Real.rpow_le_rpow_of_nonpos (by positivity) hquad (by norm_num : -(1 / 8 : ℝ) ≤ 0)
    have h_sp : (((99 / 100 : ℝ) * ξ₀) ^ 2) ^ (-(1 / 8 : ℝ)) =
        (99 / 100 : ℝ) ^ (-(1 / 4 : ℝ)) * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      rw [mul_pow, Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_natCast ξ₀ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hξ_pos.le]
      norm_num
    have h_c : (99 / 100 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 101 / 100 := by
      rw [Real.rpow_neg (by positivity), inv_le_comm₀ (by positivity) (by positivity)]
      have h4 : ((101 / 100 : ℝ)⁻¹) ^ (4 : ℕ) ≤ ((99 / 100 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((99 / 100 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by positivity) _)
        (by norm_num : (4 : ℕ) ≠ 0)).mp h4
    calc (1 + (ξ₀ + u) ^ 2) ^ (-(1 / 8 : ℝ))
        ≤ (((99 / 100 : ℝ) * ξ₀) ^ 2) ^ (-(1 / 8 : ℝ)) := h_rp
      _ = (99 / 100 : ℝ) ^ (-(1 / 4 : ℝ)) * ξ₀ ^ (-(1 / 4 : ℝ)) := h_sp
      _ ≤ (101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right h_c (Real.rpow_nonneg hξ_pos.le _)
  have hphi_negA_lb : (99 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ)) ≤ phiFun w N (-A) := by
    have h_eq := phiFun_eq_rpow_of_abs hN_pos (h_sum_abs_left (-A) ⟨h_mid_le_A.le, le_rfl⟩)
    rw [h_eq]
    have hquad : 1 + (ξ₀ + -A) ^ 2 ≤ (103 / 100 : ℝ) * ξ₀ ^ 2 := by
      have h1 : 0 ≤ ξ₀ + -A := by linarith
      have h2 : ξ₀ + -A ≤ ξ₀ := by linarith
      have hξ_large : 10000 ≤ ξ₀ ^ 2 := by
        dsimp [ξ₀]
        have hp : 3 < Real.pi := Real.pi_gt_three
        have h100 : 100 ≤ Real.pi / w := by rw [le_div_iff₀ hw0]; linarith
        nlinarith
      nlinarith
    have h_rp := Real.rpow_le_rpow_of_nonpos (by positivity) hquad (by norm_num : -(1 / 8 : ℝ) ≤ 0)
    have h_sp : ((103 / 100 : ℝ) * ξ₀ ^ 2) ^ (-(1 / 8 : ℝ)) =
        (103 / 100 : ℝ) ^ (-(1 / 8 : ℝ)) * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast ξ₀ 2,
        ← Real.rpow_mul hξ_pos.le]
      norm_num
    have h_c : (99 / 100 : ℝ) ≤ (103 / 100 : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), le_inv_comm₀ (by positivity) (by positivity)]
      have h8 : ((103 / 100 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) ≤ ((99 / 100 : ℝ)⁻¹) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast ((103 / 100 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by positivity)]
        norm_num
      exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (by positivity)
        (by norm_num : (8 : ℕ) ≠ 0)).mp h8
    calc (99 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))
        ≤ (103 / 100 : ℝ) ^ (-(1 / 8 : ℝ)) * ξ₀ ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right h_c (Real.rpow_nonneg hξ_pos.le _)
      _ = ((103 / 100 : ℝ) * ξ₀ ^ 2) ^ (-(1 / 8 : ℝ)) := h_sp.symm
      _ ≤ (1 + (ξ₀ + -A) ^ 2) ^ (-(1 / 8 : ℝ)) := h_rp
  have hA_pi : 1 / (2 * w * A) = A / Real.pi := by
    have hA2 : A ^ 2 = Real.pi / (2 * w) := Real.sq_sqrt (by positivity)
    calc 1 / (2 * w * A) = A / (2 * w * A ^ 2) := by field_simp [hA_pos.ne']
      _ = A / (2 * w * (Real.pi / (2 * w))) := by rw [hA2]
      _ = A / Real.pi := by field_simp [hw0.ne', Real.pi_ne_zero]
  have h_part2 : |reSubImCLM (∫ u in (-ξ₀ / 100)..(-A),
      Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u))| ≤
      ((101 / 100 + Real.sqrt 2 * (103 / 100)) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) +
        Real.sqrt 2 * 50 := by
    rw [hibp2, map_sub, map_sub]
    have hb1 : |reSubImCLM (Complex.exp (-Complex.I * ↑(w * (-A) ^ 2)) * ↑(phiFun w N (-A)) /
        (-2 * Complex.I * ↑(w * (-A))))| ≤ (101 / 100 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      rw [hH_negA_val, reSubImCLM_apply]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, abs_neg]
      rw [abs_of_nonneg (div_nonneg (phiFun_nonneg w N (-A)) (by positivity))]
      have h_ub := hphi_left_ub (-A) ⟨h_mid_le_A.le, le_rfl⟩
      calc phiFun w N (-A) / (2 * w * A)
          = phiFun w N (-A) * (1 / (2 * w * A)) := by ring
        _ = phiFun w N (-A) * (A / Real.pi) := by rw [hA_pi]
        _ ≤ ((101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) * (A / Real.pi) :=
            mul_le_mul_of_nonneg_right h_ub (by positivity)
        _ = (101 / 100 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by ring
    have hb2 : |reSubImCLM (Complex.exp (-Complex.I * ((w * (-ξ₀ / 100) ^ 2 : ℝ) : ℂ)) *
        ↑(phiFun w N (-ξ₀ / 100)) / (-2 * Complex.I * ((w * (-ξ₀ / 100) : ℝ) : ℂ)))| ≤ Real.sqrt 2 * 50 := by
      have hn : ‖Complex.exp (-Complex.I * ((w * (-ξ₀ / 100) ^ 2 : ℝ) : ℂ)) *
          ↑(phiFun w N (-ξ₀ / 100)) / (-2 * Complex.I * ((w * (-ξ₀ / 100) : ℝ) : ℂ))‖ ≤ 50 := by
        rw [norm_div, norm_mul]
        have hexp_norm : ‖Complex.exp (-Complex.I * ((w * (-ξ₀ / 100) ^ 2 : ℝ) : ℂ))‖ = 1 := by
          have : -Complex.I * ((w * (-ξ₀ / 100) ^ 2 : ℝ) : ℂ) =
              ((-(w * (-ξ₀ / 100) ^ 2) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have hphi1 : |phiFun w N (-ξ₀ / 100)| ≤ 1 := by
          rw [abs_of_nonneg (phiFun_nonneg w N _)]
          calc phiFun w N _ ≤ (1 + (ξ₀ + (-ξ₀ / 100)) ^ 2) ^ (-(1 / 8 : ℝ)) := phiFun_le_rpow _ _ _
            _ ≤ 1 := by
                rw [Real.rpow_neg (by positivity)]
                exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [sq_nonneg (ξ₀ + (-ξ₀ / 100))]) (by norm_num))
        have hden_norm : ‖(-2 : ℂ) * Complex.I * ((w * (-ξ₀ / 100) : ℝ) : ℂ)‖ = 2 * w * (ξ₀ / 100) := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hw0,
            abs_of_neg (by linarith : -ξ₀ / 100 < 0)]
          ring
        rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, hden_norm]
        have h_den_lb : (1 / 50 : ℝ) ≤ 2 * w * (ξ₀ / 100) := by
          dsimp [ξ₀]
          have hp : 3 < Real.pi := Real.pi_gt_three
          have heq : 2 * w * (Real.pi / w / 100) = Real.pi / 50 := by field_simp [hw0.ne']; norm_num
          rw [heq]; linarith
        calc |phiFun w N (-ξ₀ / 100)| / (2 * w * (ξ₀ / 100))
            ≤ 1 / (2 * w * (ξ₀ / 100)) := div_le_div_of_nonneg_right hphi1 (by positivity)
          _ ≤ 1 / (1 / 50) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_den_lb
          _ = 50 := by norm_num
      exact (abs_reSubIm_le _).trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
    have hrem_norm : ‖∫ u in (-ξ₀ / 100)..(-A), Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
        (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)‖ ≤
        (103 / 100 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      have hcont_phi : Continuous (phiFun w N) :=
        continuous_iff_continuousAt.mpr fun x => (differentiableAt_phiFun w N x hN_pos.ne').continuousAt
      have h1_int : IntervalIntegrable (fun u => (-deriv (phiFun w N) u) / (2 * w * A))
          volume (-ξ₀ / 100) (-A) :=
        ((continuous_deriv_phiFun w N hN_pos.ne').neg.div_const _).intervalIntegrable _ _
      have h2_int : IntervalIntegrable (fun u => ((101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) / (2 * w * u ^ 2))
          volume (-ξ₀ / 100) (-A) := by
        refine ContinuousOn.intervalIntegrable fun u hu => ?_
        have hu_neg : u < 0 := by linarith [(Set.uIcc_of_le h_mid_le_A.le ▸ hu).2]
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero (mul_ne_zero two_ne_zero hw0.ne') (pow_ne_zero 2 hu_neg.ne))).continuousWithinAt
      have hint_maj : IntervalIntegrable (fun u =>
          (-deriv (phiFun w N) u) / (2 * w * A) +
            ((101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) / (2 * w * u ^ 2))
          volume (-ξ₀ / 100) (-A) := h1_int.add h2_int
      have hnb : ‖∫ u in (-ξ₀ / 100)..(-A), Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
          (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)‖ ≤
          ∫ u in (-ξ₀ / 100)..(-A),
            (-deriv (phiFun w N) u) / (2 * w * A) +
              ((101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) / (2 * w * u ^ 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le h_mid_le_A.le ?_ hint_maj
        filter_upwards with u hu
        have hu_cc : u ∈ Set.Icc (-ξ₀ / 100) (-A) := ⟨hu.1.le, hu.2⟩
        have hu_neg : u < 0 := by linarith [hu.2]
        have hu_abs : A ≤ -u := by linarith [hu.2]
        have hd_nonpos : deriv (phiFun w N) u ≤ 0 := h_deriv_nonpos2 u hu_cc
        have hphi_nonneg : 0 ≤ phiFun w N u := phiFun_nonneg w N u
        have hphi_ub := hphi_left_ub u hu_cc
        rw [norm_div, norm_mul, norm_neg, Complex.norm_I, div_one]
        have hexp_norm : ‖Complex.exp (-Complex.I * ↑(w * u ^ 2))‖ = 1 := by
          have : -Complex.I * (↑(w * u ^ 2) : ℂ) = ↑(-(w * u ^ 2)) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos (by positivity) (sq_pos_of_neg hu_neg))]
        have h_num_le : |deriv (phiFun w N) u * u - phiFun w N u| ≤
            (-deriv (phiFun w N) u) * (-u) + (101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ)) := by
          calc |deriv (phiFun w N) u * u - phiFun w N u|
              ≤ |deriv (phiFun w N) u * u| + |phiFun w N u| := abs_sub _ _
            _ = (-deriv (phiFun w N) u) * (-u) + phiFun w N u := by
                rw [abs_mul, abs_of_nonpos hd_nonpos, abs_of_neg hu_neg, abs_of_nonneg hphi_nonneg]
            _ ≤ (-deriv (phiFun w N) u) * (-u) + (101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ)) :=
                add_le_add le_rfl hphi_ub
        have hdiv_le : ((-deriv (phiFun w N) u) * (-u) + (101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) /
            (2 * w * u ^ 2) ≤
            (-deriv (phiFun w N) u) / (2 * w * A) +
              ((101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) / (2 * w * u ^ 2) := by
          rw [add_div]
          refine add_le_add ?_ le_rfl
          have heq_t : (-deriv (phiFun w N) u) * (-u) / (2 * w * u ^ 2) =
              (-deriv (phiFun w N) u) / (2 * w * (-u)) := by
            field_simp [hu_neg.ne']
          rw [heq_t]
          exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
        exact (div_le_div_of_nonneg_right h_num_le (by positivity)).trans hdiv_le
      have hnb_split := hnb.trans_eq (intervalIntegral.integral_add h1_int h2_int)
      have hi1 : ∫ u in (-ξ₀ / 100)..(-A), (-deriv (phiFun w N) u) / (2 * w * A) ≤
          (2 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ)) / (2 * w * A) := by
        have hd : ∀ u ∈ Set.uIcc (-ξ₀ / 100) (-A),
            HasDerivAt (fun t => -(phiFun w N t / (2 * w * A))) ((-deriv (phiFun w N) u) / (2 * w * A)) u := by
          intro u _
          have hphi : HasDerivAt (phiFun w N) (deriv (phiFun w N) u) u :=
            (differentiableAt_phiFun w N u hN_pos.ne').hasDerivAt
          refine (hphi.div_const (2 * w * A)).neg.congr_deriv ?_
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_deriv_phiFun w N hN_pos.ne').neg.div_const _).intervalIntegrable _ _)
        rw [hftc]
        have hdiff : phiFun w N (-ξ₀ / 100) - phiFun w N (-A) ≤ (2 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ)) := by
          have h_ub := hphi_left_ub (-ξ₀ / 100) ⟨le_rfl, h_mid_le_A.le⟩
          linarith [hphi_negA_lb]
        calc -(phiFun w N (-A) / (2 * w * A)) - -(phiFun w N (-ξ₀ / 100) / (2 * w * A))
            = (phiFun w N (-ξ₀ / 100) - phiFun w N (-A)) / (2 * w * A) := by ring
          _ ≤ ((2 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) / (2 * w * A) :=
              div_le_div_of_nonneg_right hdiff (by positivity)
      have hi2 : ∫ u in (-ξ₀ / 100)..(-A), ((101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) / (2 * w * u ^ 2) ≤
          ((101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) / (2 * w * A) := by
        let c0 := (101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))
        have hd : ∀ u ∈ Set.uIcc (-ξ₀ / 100) (-A),
            HasDerivAt (fun t => -(c0 / (2 * w * t))) (c0 / (2 * w * u ^ 2)) u := by
          intro u hu
          have hu_neg : u < 0 := by linarith [(Set.uIcc_of_le h_mid_le_A.le ▸ hu).2]
          have hden : HasDerivAt (fun t : ℝ => 2 * w * t) (2 * w) u := by
            simpa using (hasDerivAt_id u).const_mul (2 * w)
          refine ((hden.inv (mul_ne_zero (mul_ne_zero two_ne_zero hw0.ne') hu_neg.ne)).const_mul c0).neg.congr_deriv ?_
          field_simp [hw0.ne', hu_neg.ne']
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (ContinuousOn.intervalIntegrable fun u hu => by
            have hu_neg : u < 0 := by linarith [(Set.uIcc_of_le h_mid_le_A.le ▸ hu).2]
            exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
              (mul_ne_zero (mul_ne_zero two_ne_zero hw0.ne') (pow_ne_zero 2 hu_neg.ne))).continuousWithinAt)
        rw [hftc]
        have h_neg1 : -(c0 / (2 * w * (-A))) = c0 / (2 * w * A) := by ring
        have h_neg2 : -(c0 / (2 * w * (-ξ₀ / 100))) = c0 / (2 * w * (ξ₀ / 100)) := by ring
        have hc0 : 0 ≤ c0 := mul_nonneg (by norm_num) (Real.rpow_nonneg hξ_pos.le _)
        have hpos2 : 0 ≤ c0 / (2 * w * (ξ₀ / 100)) := div_nonneg hc0 (by positivity)
        rw [h_neg1, h_neg2]
        exact sub_le_self _ hpos2
      calc ‖∫ u in (-ξ₀ / 100)..(-A), Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
            (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)‖
          ≤ ((2 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) / (2 * w * A) +
              ((101 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) / (2 * w * A) := hnb_split.trans (add_le_add hi1 hi2)
        _ = ((103 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) * (1 / (2 * w * A)) := by ring
        _ = ((103 / 100 : ℝ) * ξ₀ ^ (-(1 / 4 : ℝ))) * (A / Real.pi) := by rw [hA_pi]
        _ = (103 / 100 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by ring
    have hb3 : |reSubImCLM (∫ u in (-ξ₀ / 100)..(-A), Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
        (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I))| ≤
        (Real.sqrt 2 * (103 / 100) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      refine (abs_reSubIm_le _).trans ?_
      calc Real.sqrt 2 * ‖∫ u in (-ξ₀ / 100)..(-A), _‖
          ≤ Real.sqrt 2 * ((103 / 100 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrem_norm (Real.sqrt_nonneg _)
        _ = (Real.sqrt 2 * (103 / 100) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by ring
    have h_sum_eq : ((101 / 100 + Real.sqrt 2 * (103 / 100)) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) =
        (101 / 100 / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) +
          (Real.sqrt 2 * (103 / 100) / Real.pi) * A * ξ₀ ^ (-(1 / 4 : ℝ)) := by
      ring
    have h_tr1 := abs_sub
      (reSubImCLM (Complex.exp (-Complex.I * ↑(w * (-A) ^ 2)) * ↑(phiFun w N (-A)) /
        (-2 * Complex.I * ↑(w * (-A)))) -
       reSubImCLM (Complex.exp (-Complex.I * ((w * (-ξ₀ / 100) ^ 2 : ℝ) : ℂ)) *
        ↑(phiFun w N (-ξ₀ / 100)) / (-2 * Complex.I * ((w * (-ξ₀ / 100) : ℝ) : ℂ))))
      (reSubImCLM (∫ u in (-ξ₀ / 100)..(-A), Complex.exp (-Complex.I * ↑(w * u ^ 2)) *
        (((deriv (phiFun w N) u * u - phiFun w N u) / (2 * w * u ^ 2) : ℝ) : ℂ) / (-Complex.I)))
    have h_tr2 := abs_sub
      (reSubImCLM (Complex.exp (-Complex.I * ↑(w * (-A) ^ 2)) * ↑(phiFun w N (-A)) /
        (-2 * Complex.I * ↑(w * (-A)))))
      (reSubImCLM (Complex.exp (-Complex.I * ((w * (-ξ₀ / 100) ^ 2 : ℝ) : ℂ)) *
        ↑(phiFun w N (-ξ₀ / 100)) / (-2 * Complex.I * ((w * (-ξ₀ / 100) : ℝ) : ℂ))))
    exact h_tr1.trans ((add_le_add h_tr2 le_rfl).trans
      ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by rw [h_sum_eq]; ring)))
  refine (abs_add_le _ _).trans ((add_le_add h_part1 h_part2).trans ?_)
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

theorem solution_body :
    ¬ (∀ (d : ℕ), 1 ≤ d →
      ∀ (s : ℝ), 0 < s →
      ∀ (η : OMA.S_mo_419683.E d → ℝ), OMA.S_mo_419683.IsBump η →
      ∃ (m C N₀ : ℝ), 0 ≤ m ∧ 0 < C ∧ 1 ≤ N₀ ∧
        ∀ (v : OMA.S_mo_419683.E d), v ≠ 0 →
        ∀ (w : ℝ), |w| ≤ 1 →
        ∀ (N : ℝ), N₀ ≤ N →
          ‖∫ ξ : OMA.S_mo_419683.E d,
            Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ v ξ - w * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              ((η ((N⁻¹ : ℝ) • ξ) : ℝ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) : ℂ)‖ ≤ C / ‖v‖ ^ m) := by
  intro h
  obtain ⟨m, C, N₀, _hm, hC, hN₀, h_est⟩ := h 1 le_rfl (1 / 8 : ℝ) (by norm_num) eta1 isBump_eta1
  obtain ⟨K, hK, hK_bd⟩ := eta1_pt1_deriv_bound
  let C_tail : ℝ := Real.sqrt 2 * ((4 * K + 6) / 12) + Real.sqrt 2 * (50 * (4 * K + 7))
  have hC_tail_pos : 0 ≤ C_tail := by dsimp [C_tail]; positivity
  -- Choose w small so that:
  -- 1) w ≤ 1 / 100000
  -- 2) N₀ ≤ 10 / w
  -- 3) (1 / 4 : ℝ) * (1 / 2 : ℝ) * w ^ (-(1 / 4 : ℝ)) > Real.sqrt 2 * C + C_tail + 1
  let B0 : ℝ := 8 * (Real.sqrt 2 * C + C_tail + 1)
  have hB0_pos : 0 < B0 := by positivity
  let w : ℝ := min (1 / 100000 : ℝ) (min (10 / N₀) (B0 ^ (-4 : ℝ)))
  have hw0 : 0 < w := by
    have h1 : 0 < (1 / 100000 : ℝ) := by norm_num
    have h2 : 0 < 10 / N₀ := by positivity
    have h3 : 0 < B0 ^ (-4 : ℝ) := by positivity
    exact lt_min h1 (lt_min h2 h3)
  have hw1 : w ≤ 1 / 100000 := min_le_left _ _
  have hw_le1 : |w| ≤ 1 := by
    rw [abs_of_pos hw0]
    linarith
  have hw_N0 : N₀ ≤ 10 / w := by
    have h1 : w ≤ 10 / N₀ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : w * N₀ ≤ 10 := (le_div_iff₀ (by linarith)).mp h1
    exact (le_div_iff₀ hw0).mpr (by linarith)
  have hw_B0 : B0 ≤ w ^ (-(1 / 4 : ℝ)) := by
    have h1 : w ≤ B0 ^ (-4 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (B0 ^ (-4 : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ w ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hw0 h1 (by norm_num)
    have h3 : (B0 ^ (-4 : ℝ)) ^ (-(1 / 4 : ℝ)) = B0 := by
      rw [← Real.rpow_mul hB0_pos.le]
      norm_num
    linarith
  let N := 10 / w
  let ξ₀ := Real.pi / w
  let A := Real.sqrt (Real.pi / (2 * w))
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hξ_pos : 0 < ξ₀ := by dsimp [ξ₀]; positivity
  have h_bound := h_est e0 e0_ne_zero w hw_le1 N hw_N0
  rw [norm_e0, Real.one_rpow, div_one] at h_bound
  -- Rewrite the E1 integral as a shifted 1D interval integral over [-2N - ξ₀, 2N - ξ₀]
  have heq_e1 : (∫ ξ : E1,
      Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ e0 ξ - w * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        ((eta1 ((N⁻¹ : ℝ) • ξ) : ℝ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ)) =
      ∫ x : ℝ,
        Complex.exp (Complex.I * ((2 * Real.pi * x - w * x ^ 2 : ℝ) : ℂ)) *
          ((eta1 (pt1 (x / N)) : ℝ) : ℂ) * (((1 + x ^ 2) ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ) := by
    rw [integral_e1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hsmul : (N⁻¹ : ℝ) • pt1 x = pt1 (x / N) := by
      ext i; simp [pt1, div_eq_mul_inv, mul_comm]
    dsimp only
    rw [inner_e0_pt1, norm_sq_pt1, hsmul]
  have h_shift : (∫ x : ℝ,
      Complex.exp (Complex.I * ((2 * Real.pi * x - w * x ^ 2 : ℝ) : ℂ)) *
        ((eta1 (pt1 (x / N)) : ℝ) : ℂ) * (((1 + x ^ 2) ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi ^ 2 / w : ℝ) : ℂ)) *
        ∫ u : ℝ, Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u) := by
    rw [← integral_add_right_eq_self _ ξ₀]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hphase : Complex.exp (Complex.I * ((2 * Real.pi * (u + ξ₀) - w * (u + ξ₀) ^ 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi ^ 2 / w : ℝ) : ℂ)) * Complex.exp (-Complex.I * ↑(w * u ^ 2)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [ξ₀]
      push_cast
      field_simp [hw0.ne']
      ring
    have harg : u + ξ₀ = ξ₀ + u := add_comm u ξ₀
    dsimp [phiFun]
    rw [hphase, harg]
    push_cast
    ring
  have h_supp_interval : (∫ u : ℝ, Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) =
      ∫ u in (-2 * N - ξ₀)..(2 * N - ξ₀),
        Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u) := by
    have hzero_out : ∀ u ∉ Set.Icc (-2 * N - ξ₀) (2 * N - ξ₀),
        Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u) = 0 := by
      intro u hu
      have h_abs : 2 * N ≤ |ξ₀ + u| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with hu_lo | hu_hi
        · have hneg : ξ₀ + u < 0 := by linarith
          rw [abs_of_neg hneg]
          linarith
        · have hpos : 0 ≤ ξ₀ + u := by linarith
          rw [abs_of_nonneg hpos]
          linarith
      rw [phiFun_eq_zero_of_abs hN_pos h_abs, Complex.ofReal_zero, mul_zero]
    have h_ab : -2 * N - ξ₀ ≤ 2 * N - ξ₀ := by linarith
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h_ab]
  have hnorm_eq : ‖∫ u in (-2 * N - ξ₀)..(2 * N - ξ₀),
      Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)‖ ≤ C := by
    rw [heq_e1, h_shift, h_supp_interval, norm_mul] at h_bound
    have hexp_norm : ‖Complex.exp (Complex.I * ↑(Real.pi ^ 2 / w))‖ = 1 := by
      have : Complex.I * (↑(Real.pi ^ 2 / w) : ℂ) = ↑(Real.pi ^ 2 / w) * Complex.I := mul_comm _ _
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rwa [hexp_norm, one_mul] at h_bound
  -- Split [-2N - ξ₀, 2N - ξ₀] at -A and A
  have hcont_integrand : Continuous (fun u : ℝ => Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_pow 2))))).mul
      (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x =>
        (differentiableAt_phiFun w N x hN_pos.ne').continuousAt))
  have hA_le_big : A ≤ ξ₀ / 100 := (A_lt_xi_div_100 hw0 hw1).le
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_integrand.intervalIntegrable (μ := volume) (-2 * N - ξ₀) (-A))
    (hcont_integrand.intervalIntegrable (μ := volume) (-A) (2 * N - ξ₀))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_integrand.intervalIntegrable (μ := volume) (-A) A)
    (hcont_integrand.intervalIntegrable (μ := volume) A (2 * N - ξ₀))).symm
  have h_all_re : reSubImCLM (∫ u in (-2 * N - ξ₀)..(2 * N - ξ₀),
      Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) =
      reSubImCLM (∫ u in (-2 * N - ξ₀)..(-A), Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) +
      reSubImCLM (∫ u in (-A)..A, Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) +
      reSubImCLM (∫ u in A..(2 * N - ξ₀), Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) := by
    rw [hsplit1, hsplit2, map_add, map_add]
    ring
  have h_core := core_lower_bound hw0 hw1
  have h_rt := right_tail_bound hw0 hw1 hK hK_bd
  have h_lt := left_tail_bound hw0 hw1 hK hK_bd
  dsimp only at h_core h_rt h_lt
  change (198 / 100 : ℝ) * A * ξ₀ ^ (-(1 / 4 : ℝ)) ≤ _ at h_core
  -- Lower bound A * ξ₀ ^ (-(1/4)) ≥ (1 / 2) * w ^ (-(1/4))
  have hS_lb : (1 / 2 : ℝ) * w ^ (-(1 / 4 : ℝ)) ≤ A * ξ₀ ^ (-(1 / 4 : ℝ)) := by
    have hA_sq : A ^ 2 = Real.pi / (2 * w) := Real.sq_sqrt (by positivity)
    have hA_pow : A = (Real.pi / 2) ^ (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) := by
      dsimp [A]
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, show (Real.pi * (2 * w)⁻¹) = (Real.pi / 2) * w⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one w, ← Real.rpow_mul hw0.le]
      norm_num
    have hξ_pow : ξ₀ ^ (-(1 / 4 : ℝ)) = Real.pi ^ (-(1 / 4 : ℝ)) * w ^ (1 / 4 : ℝ) := by
      dsimp [ξ₀]
      rw [div_eq_mul_inv, Real.mul_rpow Real.pi_pos.le (by positivity), ← Real.rpow_neg_one w,
        ← Real.rpow_mul hw0.le]
      norm_num
    rw [hA_pow, hξ_pow]
    have hw_comb : w ^ (-(1 / 2 : ℝ)) * w ^ (1 / 4 : ℝ) = w ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hw0]
      norm_num
    have h_const_lb : (1 / 2 : ℝ) ≤ (Real.pi / 2) ^ (1 / 2 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ)) := by
      have hp : 3 < Real.pi := Real.pi_gt_three
      have h1 : (Real.pi / 2) ^ (1 / 2 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ)) =
          (Real.pi / 4) ^ (1 / 4 : ℝ) := by
        have h_pi_split : (Real.pi / 2) ^ (1 / 2 : ℝ) = Real.pi ^ (1 / 2 : ℝ) * 2 ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow Real.pi_pos.le (by positivity), ← Real.rpow_neg_one (2 : ℝ),
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h_pi_split]
        calc Real.pi ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ))
            = (Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ))) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
          _ = Real.pi ^ (1 / 4 : ℝ) * (4 : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_add Real.pi_pos, show (1 / 2 : ℝ) + -(1 / 4 : ℝ) = 1 / 4 by norm_num]
              congr 1
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
          _ = (Real.pi / 4) ^ (1 / 4 : ℝ) := by
              rw [show (Real.pi / 4 : ℝ) = Real.pi * (4 : ℝ)⁻¹ from div_eq_mul_inv Real.pi 4,
                Real.mul_rpow Real.pi_pos.le (by positivity),
                ← Real.rpow_neg_one (4 : ℝ), ← Real.rpow_mul (by norm_num)]
              norm_num
      rw [h1]
      have h_pow4 : (1 / 2 : ℝ) ^ (4 : ℕ) ≤ ((Real.pi / 4) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((Real.pi / 4) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]
        norm_num
        linarith
      exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by positivity) _)
        (by norm_num : (4 : ℕ) ≠ 0)).mp h_pow4
    calc (1 / 2 : ℝ) * w ^ (-(1 / 4 : ℝ))
        ≤ ((Real.pi / 2) ^ (1 / 2 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ))) * w ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right h_const_lb (Real.rpow_nonneg hw0.le _)
      _ = (Real.pi / 2) ^ (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) *
            (Real.pi ^ (-(1 / 4 : ℝ)) * w ^ (1 / 4 : ℝ)) := by
          rw [← hw_comb]; ring
  -- Bound the tail coefficient using pi > 3 and sqrt 2 < 3/2
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h_coeff : (198 / 100 : ℝ) - ((1 + Real.sqrt 2) / Real.pi) -
      ((101 / 100 + Real.sqrt 2 * (103 / 100)) / Real.pi) ≥ 1 / 4 := by
    have h1 : (1 + Real.sqrt 2) / Real.pi < (1 + 3 / 2) / 3 := by
      exact (div_lt_div_of_pos_right (by linarith) Real.pi_pos).trans
        (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi3)
    have h2 : (101 / 100 + Real.sqrt 2 * (103 / 100)) / Real.pi < (101 / 100 + (3 / 2) * (103 / 100)) / 3 := by
      have hnum : 101 / 100 + Real.sqrt 2 * (103 / 100) < 101 / 100 + (3 / 2) * (103 / 100) := by linarith
      exact (div_lt_div_of_pos_right hnum Real.pi_pos).trans
        (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi3)
    linarith
  have h_comb : (1 / 4 : ℝ) * (A * ξ₀ ^ (-(1 / 4 : ℝ))) - C_tail ≤
      reSubImCLM (∫ u in (-2 * N - ξ₀)..(2 * N - ξ₀),
        Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) := by
    have hAξ_nn : 0 ≤ A * ξ₀ ^ (-(1 / 4 : ℝ)) := mul_nonneg hA_pos.le (Real.rpow_nonneg hξ_pos.le _)
    have h_lt_abs := (abs_le.mp h_lt).1
    have h_rt_abs := (abs_le.mp h_rt).1
    have h_m1 : (1 / 4 : ℝ) * (A * ξ₀ ^ (-(1 / 4 : ℝ))) ≤
        ((198 / 100 : ℝ) - ((1 + Real.sqrt 2) / Real.pi) -
          ((101 / 100 + Real.sqrt 2 * (103 / 100)) / Real.pi)) * (A * ξ₀ ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right h_coeff hAξ_nn
    rw [h_all_re]
    dsimp [C_tail] at *
    linarith
  have h_re_ub : reSubImCLM (∫ u in (-2 * N - ξ₀)..(2 * N - ξ₀),
      Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)) ≤ Real.sqrt 2 * C := by
    have h1 := (abs_le.mp (abs_reSubIm_le (∫ u in (-2 * N - ξ₀)..(2 * N - ξ₀),
      Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)))).2
    have h2 : Real.sqrt 2 * ‖∫ u in (-2 * N - ξ₀)..(2 * N - ξ₀),
        Complex.exp (-Complex.I * ↑(w * u ^ 2)) * ↑(phiFun w N u)‖ ≤ Real.sqrt 2 * C :=
      mul_le_mul_of_nonneg_left hnorm_eq (Real.sqrt_nonneg _)
    exact h1.trans h2
  have h_final_contra : Real.sqrt 2 * C + C_tail + 1 ≤ Real.sqrt 2 * C + C_tail := by
    have h1 : Real.sqrt 2 * C + C_tail + 1 = (1 / 8 : ℝ) * B0 := by dsimp [B0]; ring
    have h2 : (1 / 8 : ℝ) * B0 ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * w ^ (-(1 / 4 : ℝ))) := by linarith
    have h3 : (1 / 4 : ℝ) * ((1 / 2 : ℝ) * w ^ (-(1 / 4 : ℝ))) ≤ (1 / 4 : ℝ) * (A * ξ₀ ^ (-(1 / 4 : ℝ))) := by
      linarith
    linarith
  linarith

end OMA.P_mo_419683

theorem OMA.solution : type_of% @OMA.S_mo_419683.main :=
  OMA.P_mo_419683.solution_body
