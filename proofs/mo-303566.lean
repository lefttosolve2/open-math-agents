import OMAStatements.S_mo_303566

-- Problem: Estimates for the Sobolev inequality
-- Upstream: formal-conjectures statements/mo-303566.lean:0 (declaration OMA.S_mo_303566.main)
-- Credit: @bosebaer123 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO303566Proof

open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff

private abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Part 1: Support, integrability, and scaling helpers -/

private lemma fderiv_eq_zero_of_notMem_open {N : ℕ} {Ω : Set (Space N)}
    {u : Space N → ℝ} (hsupp : tsupport u ⊆ Ω) {y : Space N} (hy : y ∉ Ω) :
    fderiv ℝ u y = 0 := by
  have hy_not : y ∉ tsupport u := fun h => hy (hsupp h)
  have hopen : IsOpen (tsupport u)ᶜ := (isClosed_tsupport u).isOpen_compl
  have hev : u =ᶠ[nhds y] 0 := by
    filter_upwards [hopen.mem_nhds hy_not] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  rw [hev.fderiv_eq]
  exact fderiv_const_apply (0 : ℝ)

private lemma hasCompactSupport_fderiv {N : ℕ} {u : Space N → ℝ}
    (hu_supp : HasCompactSupport u) :
    HasCompactSupport (fderiv ℝ u) := by
  refine HasCompactSupport.of_support_subset_isCompact hu_supp fun y hy => ?_
  by_contra hnot
  have hopen : IsOpen (tsupport u)ᶜ := (isClosed_tsupport u).isOpen_compl
  have hev : u =ᶠ[nhds y] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hzero : fderiv ℝ u y = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  exact hy hzero

private lemma map_add_smul_volume {N : ℕ} (x : Space N) {t : ℝ} (ht : 0 < t) :
    Measure.map (fun w : Space N => x + t • w) (volume : Measure (Space N)) =
      ENNReal.ofReal ((t ^ N)⁻¹) • (volume : Measure (Space N)) := by
  ext s hs
  have hmeas : Measurable (fun w : Space N => x + t • w) := by fun_prop
  rw [Measure.map_apply hmeas hs, Measure.smul_apply, smul_eq_mul]
  have hpre : (fun w : Space N => x + t • w) ⁻¹' s =
      (fun w : Space N => t • w) ⁻¹' ((fun z : Space N => x + z) ⁻¹' s) := rfl
  rw [hpre, Measure.addHaar_preimage_smul volume ht.ne', finrank_euclideanSpace_fin,
      measure_preimage_add, abs_of_pos (inv_pos.mpr (pow_pos ht N))]

private lemma lintegral_Ioi_rpow_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (-c ^ (a + 1) / (a + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hc)]
  · rw [integral_Ioi_rpow_of_lt ha hc]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hc.trans ht).le _

private lemma volume_ball_pos {N : ℕ} :
    0 < (volume : Measure (Space N)) (ball (0 : Space N) 1) :=
  isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩

private lemma volume_ball_lt_top {N : ℕ} :
    (volume : Measure (Space N)) (ball (0 : Space N) 1) < ⊤ :=
  isBounded_ball.measure_lt_top

private lemma measure_singleton_space {N : ℕ} (hN : 1 ≤ N) (x : Space N) :
    (volume : Measure (Space N)) ({x} : Set (Space N)) = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial (Space N) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hN⟩ 1, ?_⟩⟩
    intro h
    have h1 := congr_arg (fun v : Space N => v ⟨0, hN⟩) h
    simp at h1
  exact measure_singleton x

private lemma ray_ftc_bound {N : ℕ} {u : Space N → ℝ} (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_supp : HasCompactSupport u) (x w : Space N) (hw : w ≠ 0) :
    ENNReal.ofReal |u x| ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖) := by
  obtain ⟨R, hR⟩ := hu_supp.isBounded.subset_closedBall (0 : Space N)
  set T : ℝ := (max R 0 + ‖x‖ + 1) / ‖w‖
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hT_pos : 0 < T := by
    dsimp [T]; positivity
  have huT : u (x + T • w) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle : dist (x + T • w) 0 ≤ R := hR hmem
    rw [dist_zero_right] at hle
    have hnorm_Tw : ‖T • w‖ = max R 0 + ‖x‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg hT_pos.le]
      dsimp [T]; field_simp [hw_pos.ne']
    have htri : ‖T • w‖ - ‖x‖ ≤ ‖x + T • w‖ := by
      have := norm_sub_norm_le (x + T • w) x
      have hsub : x + T • w - x = T • w := by abel
      rw [hsub] at this
      have h2 := norm_add_le (x + T • w) (-x)
      rw [norm_neg, show x + T • w + -x = T • w by abel] at h2
      linarith
    linarith [le_max_left R 0]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ => u (x + s • w)) (fderiv ℝ u (x + t • w) w) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    have h2 : HasFDerivAt u (fderiv ℝ u (x + t • w)) (x + t • w) :=
      (hu_smooth.differentiable (by simp) _).hasFDerivAt
    exact h2.comp_hasDerivAt t h1
  have hcont_d : Continuous (fun t : ℝ => fderiv ℝ u (x + t • w) w) := by
    have hfd : Continuous (fderiv ℝ u) := hu_smooth.continuous_fderiv (by simp)
    have hpath : Continuous (fun t : ℝ => x + t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hfd.comp hpath).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_d.intervalIntegrable 0 T)
  simp only [zero_smul, add_zero, huT, zero_sub] at hftc
  have habs : |u x| ≤ ∫ t in Ioc 0 T, ‖fderiv ℝ u (x + t • w)‖ * ‖w‖ := by
    have h1 : |u x| = ‖∫ t in (0 : ℝ)..T, fderiv ℝ u (x + t • w) w‖ := by
      rw [hftc, norm_neg, Real.norm_eq_abs]
    rw [h1, intervalIntegral.integral_of_le hT_pos.le]
    calc ‖∫ t in Ioc 0 T, fderiv ℝ u (x + t • w) w‖
        ≤ ∫ t in Ioc 0 T, ‖fderiv ℝ u (x + t • w) w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc 0 T, ‖fderiv ℝ u (x + t • w)‖ * ‖w‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) ?_
            (Eventually.of_forall fun t => ContinuousLinearMap.le_opNorm _ w)
          have hcont_n : Continuous (fun t : ℝ => ‖fderiv ℝ u (x + t • w)‖ * ‖w‖) :=
            (((hu_smooth.continuous_fderiv (by simp)).comp
              (continuous_const.add (continuous_id.smul continuous_const))).norm).mul continuous_const
          exact hcont_n.integrableOn_Ioc
  have hcont_n : Continuous (fun t : ℝ => ‖fderiv ℝ u (x + t • w)‖ * ‖w‖) :=
    (((hu_smooth.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).norm).mul continuous_const
  calc ENNReal.ofReal |u x|
      ≤ ENNReal.ofReal (∫ t in Ioc 0 T, ‖fderiv ℝ u (x + t • w)‖ * ‖w‖) :=
        ENNReal.ofReal_le_ofReal habs
    _ = ∫⁻ t in Ioc 0 T, ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖) :=
        ofReal_integral_eq_lintegral_ofReal hcont_n.integrableOn_Ioc
          (Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖) :=
        lintegral_mono_set Ioc_subset_Ioi_self

/-! ### Part 2: Case N = 1 -/

private lemma case_one :
    ∀ Ω : Set (Space 1), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ q : ℝ, 1 < q →
        ∀ u : Space 1 → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
          tsupport u ⊆ Ω →
            (∫ x in Ω, |u x| ^ q) ^ (1 / q) ≤
              1 * (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (1 : ℝ)) *
                (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) := by
  intro Ω hΩ_open hΩ_bdd q hq u hu_smooth hu_supp hsupp
  simp only [one_mul, div_one, sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
  set e₀ : Space 1 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h; have := congr_arg norm h; simp [he₀_norm] at this
  -- Measure-preserving linear isometry ℝ ≃ₗᵢ[ℝ] Space 1
  let iso : ℝ ≃ₗᵢ[ℝ] Space 1 :=
    { toFun := fun t => t • e₀
      invFun := fun v => v 0
      map_add' := fun a b => add_smul a b e₀
      map_smul' := fun r t => by simp [smul_smul]
      left_inv := fun t => by change (t • e₀) 0 = t; simp [e₀]
      right_inv := fun v => by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        change (v 0 • e₀) 0 = v 0
        simp [e₀]
      norm_map' := fun t => by
        change ‖t • e₀‖ = ‖t‖
        rw [norm_smul, he₀_norm, mul_one] }
  have hiso_apply : ∀ t : ℝ, iso t = t • e₀ := fun _ => rfl
  have hiso_mp : MeasurePreserving (fun t : ℝ => iso t) volume volume :=
    iso.measurePreserving
  -- Pointwise bound |u x| ≤ ∫ y in Ω, ‖fderiv ℝ u y‖
  have hfd_cont : Continuous (fun y : Space 1 => ‖fderiv ℝ u y‖) :=
    (hu_smooth.continuous_fderiv (by simp)).norm
  have hfd_supp : HasCompactSupport (fun y : Space 1 => ‖fderiv ℝ u y‖) :=
    (hasCompactSupport_fderiv hu_supp).norm
  have hfd_int : Integrable (fun y : Space 1 => ‖fderiv ℝ u y‖) volume :=
    hfd_cont.integrable_of_hasCompactSupport hfd_supp
  have hpt : ∀ x : Space 1, |u x| ≤ ∫ y in Ω, ‖fderiv ℝ u y‖ := by
    intro x
    have hray := ray_ftc_bound hu_smooth hu_supp x e₀ he₀_ne
    simp only [he₀_norm, mul_one] at hray
    have hshift_mp : MeasurePreserving (fun t : ℝ => x + t • e₀) volume volume := by
      have h1 : (fun t : ℝ => x + t • e₀) = (fun z => x + z) ∘ iso := by
        ext t; simp [hiso_apply]
      rw [h1]
      exact (measurePreserving_add_left volume x).comp hiso_mp
    have hle_all : ENNReal.ofReal |u x| ≤ ∫⁻ y : Space 1, ENNReal.ofReal ‖fderiv ℝ u y‖ := by
      calc ENNReal.ofReal |u x|
          ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ‖fderiv ℝ u (x + t • e₀)‖ := hray
        _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal ‖fderiv ℝ u (x + t • e₀)‖ :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ y : Space 1, ENNReal.ofReal ‖fderiv ℝ u y‖ :=
            hshift_mp.lintegral_comp (hfd_cont.measurable.ennreal_ofReal)
    have hlin_eq : ∫⁻ y : Space 1, ENNReal.ofReal ‖fderiv ℝ u y‖ =
        ENNReal.ofReal (∫ y in Ω, ‖fderiv ℝ u y‖) := by
      have hrestrict : (∫⁻ y : Space 1, ENNReal.ofReal ‖fderiv ℝ u y‖) =
          ∫⁻ y in Ω, ENNReal.ofReal ‖fderiv ℝ u y‖ := by
        rw [← lintegral_indicator hΩ_open.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ Ω
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, fderiv_eq_zero_of_notMem_open hsupp hy]
      rw [hrestrict, ofReal_integral_eq_lintegral_ofReal hfd_int.integrableOn
        (Eventually.of_forall fun _ => norm_nonneg _)]
    rw [hlin_eq] at hle_all
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).mp hle_all
  set G : ℝ := ∫ y in Ω, ‖fderiv ℝ u y‖
  have hG0 : 0 ≤ G := integral_nonneg fun _ => norm_nonneg _
  have hq0 : 0 < q := by linarith
  have huq_int : IntegrableOn (fun x : Space 1 => |u x| ^ q) Ω volume := by
    have hc : Continuous (fun x : Space 1 => |u x| ^ q) :=
      (hu_smooth.continuous.abs).rpow_const fun _ => Or.inr hq0.le
    exact (hc.integrable_of_hasCompactSupport
      (hu_supp.abs.comp_left (g := fun y : ℝ => y ^ q) (Real.zero_rpow hq0.ne'))).integrableOn
  have hint_le : ∫ x in Ω, |u x| ^ q ≤ (volume Ω).toReal * G ^ q := by
    calc ∫ x in Ω, |u x| ^ q
        ≤ ∫ _ in Ω, G ^ q := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
            (integrableOn_const (hs := hΩ_bdd.measure_lt_top.ne))
            (Eventually.of_forall fun x => Real.rpow_le_rpow (abs_nonneg _) (hpt x) hq0.le)
      _ = (volume Ω).toReal * G ^ q := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
  calc (∫ x in Ω, |u x| ^ q) ^ (1 / q)
      ≤ ((volume Ω).toReal * G ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          hint_le (by positivity)
    _ = (volume Ω).toReal ^ (1 / q) * (G ^ q) ^ (1 / q) :=
        Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hG0 _)
    _ = (volume Ω).toReal ^ (1 / q) * G := by
        rw [← Real.rpow_mul hG0, mul_one_div_cancel hq0.ne', Real.rpow_one]

/-! ### Part 3: Riesz potential bound in ℝ≥0∞ via unit ball for N ≥ 2 -/

private lemma riesz_potential_lintegral {N : ℕ} (hN : 2 ≤ N)
    {Ω : Set (Space N)} (hΩ_open : IsOpen Ω)
    {u : Space N → ℝ} (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_supp : HasCompactSupport u) (hsupp : tsupport u ⊆ Ω) (x : Space N) :
    (volume (ball (0 : Space N) 1)) * ENNReal.ofReal |u x| ≤
      ENNReal.ofReal (1 / (N : ℝ)) *
        ∫⁻ y in Ω, ENNReal.ofReal ‖fderiv ℝ u y‖ * ENNReal.ofReal (‖y - x‖ ^ (1 - (N : ℝ))) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  set volB : ℝ≥0∞ := volume (ball (0 : Space N) 1)
  have hstep1 : volB * ENNReal.ofReal |u x| ≤
      ∫⁻ w in ball (0 : Space N) 1,
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖) := by
    have hlhs : volB * ENNReal.ofReal |u x| = ∫⁻ _ in ball (0 : Space N) 1, ENNReal.ofReal |u x| := by
      rw [setLIntegral_const, mul_comm]
    rw [hlhs]
    refine setLIntegral_mono_ae' measurableSet_ball ?_
    have hne : ∀ᵐ w : Space N ∂volume, w ≠ 0 := by
      rw [ae_iff]
      simpa using measure_singleton_space hN1 0
    filter_upwards [hne] with w hw _
    exact ray_ftc_bound hu_smooth hu_supp x w hw
  have hfd_cont : Continuous (fderiv ℝ u) := hu_smooth.continuous_fderiv (by simp)
  have hmeas_wt : Measurable (fun p : Space N × ℝ =>
      ENNReal.ofReal (‖fderiv ℝ u (x + p.2 • p.1)‖ * ‖p.1‖)) := by
    have hc : Continuous (fun p : Space N × ℝ => ‖fderiv ℝ u (x + p.2 • p.1)‖ * ‖p.1‖) :=
      ((hfd_cont.comp (continuous_const.add (continuous_snd.smul continuous_fst))).norm).mul
        continuous_fst.norm
    exact hc.measurable.ennreal_ofReal
  have hswap1 : (∫⁻ w in ball (0 : Space N) 1,
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖)) =
      ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ w in ball (0 : Space N) 1, ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖) :=
    lintegral_lintegral_swap hmeas_wt.aemeasurable
  -- Change of variables y = x + t • w for each t > 0
  have hcov : ∀ t : ℝ, 0 < t →
      (∫⁻ w in ball (0 : Space N) 1, ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖)) =
      ∫⁻ y : Space N,
        (if ‖y - x‖ < t then
          ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖y - x‖) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))
        else 0) := by
    intro t ht
    set F : Space N → ℝ≥0∞ := fun y =>
      if ‖y - x‖ < t then ENNReal.ofReal (‖fderiv ℝ u y‖ * (‖y - x‖ * t⁻¹)) else 0
    have hF_meas : Measurable F := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_lt (continuous_id.sub continuous_const).norm.measurable measurable_const
      · exact ((hfd_cont.norm.mul ((continuous_id.sub continuous_const).norm.mul
          continuous_const)).measurable).ennreal_ofReal
    have hcomp : ∀ w : Space N,
        (ball (0 : Space N) 1).indicator
          (fun w => ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖)) w = F (x + t • w) := by
      intro w
      have hsub : x + t • w - x = t • w := by abel
      have hnorm : ‖x + t • w - x‖ = t * ‖w‖ := by
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp only [F]
      by_cases hw : w ∈ ball (0 : Space N) 1
      · have hw1 : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
        have hlt : ‖x + t • w - x‖ < t := by rw [hnorm]; nlinarith
        rw [Set.indicator_of_mem hw, if_pos hlt, hnorm]
        congr 1; field_simp [ht.ne']
      · have hw1 : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw
        have hnlt : ¬ ‖x + t • w - x‖ < t := by rw [hnorm]; push Not; nlinarith
        rw [Set.indicator_of_notMem hw, if_neg hnlt]
    rw [← lintegral_indicator measurableSet_ball]
    simp_rw [hcomp]
    have hmeas_aff : Measurable (fun w : Space N => x + t • w) := by fun_prop
    have hmap := lintegral_map hF_meas hmeas_aff (μ := (volume : Measure (Space N)))
    rw [map_add_smul_volume x ht, lintegral_smul_measure, smul_eq_mul] at hmap
    rw [← hmap, ← lintegral_const_mul _ hF_meas]
    congr 1; ext y
    dsimp only [F]
    split_ifs with hlt
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : (t ^ N)⁻¹ * t⁻¹ = t ^ (-((N : ℝ) + 1)) := by
        rw [← Real.rpow_natCast t N, ← Real.rpow_neg ht.le, ← Real.rpow_neg_one t,
            ← Real.rpow_add ht]
        congr 1; ring
      calc (t ^ N)⁻¹ * (‖fderiv ℝ u y‖ * (‖y - x‖ * t⁻¹))
          = ‖fderiv ℝ u y‖ * ‖y - x‖ * ((t ^ N)⁻¹ * t⁻¹) := by ring
        _ = ‖fderiv ℝ u y‖ * ‖y - x‖ * t ^ (-((N : ℝ) + 1)) := by rw [hpow]
    · simp
  have hstep2 : (∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ w in ball (0 : Space N) 1, ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Space N,
        (if ‖y - x‖ < t then
          ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖y - x‖) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))
        else 0) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => hcov t ht
  set H : ℝ → Space N → ℝ≥0∞ := fun t y =>
    if ‖y - x‖ < t then
      ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖y - x‖) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))
    else 0
  have hmeas_ty : Measurable (Function.uncurry H) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt (continuous_snd.sub continuous_const).norm.measurable measurable_fst
    · exact (((hfd_cont.comp continuous_snd).norm.mul
        (continuous_snd.sub continuous_const).norm).measurable.ennreal_ofReal).mul
        ((measurable_fst.pow_const _).ennreal_ofReal)
  have hswap2 : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Space N, H t y) =
      ∫⁻ y : Space N, ∫⁻ t in Ioi (0 : ℝ), H t y :=
    lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := (volume : Measure (Space N))) hmeas_ty.aemeasurable
  have hinner_eval : ∀ y : Space N, y ≠ x →
      (∫⁻ t in Ioi (0 : ℝ),
        if ‖y - x‖ < t then
          ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖y - x‖) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))
        else 0) =
      ENNReal.ofReal (1 / (N : ℝ)) *
        (ENNReal.ofReal ‖fderiv ℝ u y‖ * ENNReal.ofReal (‖y - x‖ ^ (1 - (N : ℝ)))) := by
    intro y hy
    set r : ℝ := ‖y - x‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have hind : (∫⁻ t in Ioi (0 : ℝ),
          if r < t then
            ENNReal.ofReal (‖fderiv ℝ u y‖ * r) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))
          else 0) =
        ∫⁻ t in Ioi r,
          ENNReal.ofReal (‖fderiv ℝ u y‖ * r) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1))) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      congr 1; ext t
      by_cases hrt : r < t
      · have ht0 : 0 < t := hr.trans hrt
        simp [Set.indicator, mem_Ioi, hrt, ht0]
      · by_cases ht0 : 0 < t <;> simp [Set.indicator, mem_Ioi, hrt, ht0]
    have hmeas_t : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))) := by fun_prop
    rw [hind, lintegral_const_mul _ hmeas_t]
    have hlt : -((N : ℝ) + 1) < -1 := by linarith
    rw [lintegral_Ioi_rpow_of_lt hlt hr]
    have hsimp : -r ^ (-((N : ℝ) + 1) + 1) / (-((N : ℝ) + 1) + 1) = r ^ (-(N : ℝ)) / (N : ℝ) := by
      have hexp : -((N : ℝ) + 1) + 1 = -(N : ℝ) := by ring
      rw [hexp, neg_div_neg_eq]
    rw [hsimp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hr_pow : r * r ^ (-(N : ℝ)) = r ^ (1 - (N : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr, sub_eq_add_neg]
    calc ‖fderiv ℝ u y‖ * r * (r ^ (-(N : ℝ)) / (N : ℝ))
        = 1 / (N : ℝ) * (‖fderiv ℝ u y‖ * (r * r ^ (-(N : ℝ)))) := by ring
      _ = 1 / (N : ℝ) * (‖fderiv ℝ u y‖ * r ^ (1 - (N : ℝ))) := by rw [hr_pow]
  have hstep3 : (∫⁻ y : Space N, ∫⁻ t in Ioi (0 : ℝ),
        if ‖y - x‖ < t then
          ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖y - x‖) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))
        else 0) =
      ENNReal.ofReal (1 / (N : ℝ)) *
        ∫⁻ y in Ω, ENNReal.ofReal ‖fderiv ℝ u y‖ * ENNReal.ofReal (‖y - x‖ ^ (1 - (N : ℝ))) := by
    have hae : ∀ᵐ y : Space N ∂volume, y ≠ x := by
      rw [ae_iff]; simpa using measure_singleton_space hN1 x
    have hcongr : (∫⁻ y : Space N, ∫⁻ t in Ioi (0 : ℝ),
          if ‖y - x‖ < t then
            ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖y - x‖) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))
          else 0) =
        ∫⁻ y : Space N, ENNReal.ofReal (1 / (N : ℝ)) *
          (ENNReal.ofReal ‖fderiv ℝ u y‖ * ENNReal.ofReal (‖y - x‖ ^ (1 - (N : ℝ)))) :=
      lintegral_congr_ae (by filter_upwards [hae] with y hy; exact hinner_eval y hy)
    have hmeas_y : Measurable (fun y : Space N =>
        ENNReal.ofReal ‖fderiv ℝ u y‖ * ENNReal.ofReal (‖y - x‖ ^ (1 - (N : ℝ)))) := by
      fun_prop
    rw [hcongr, lintegral_const_mul _ hmeas_y]
    congr 1
    rw [← lintegral_indicator hΩ_open.measurableSet]
    congr 1; ext y
    by_cases hy : y ∈ Ω
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, fderiv_eq_zero_of_notMem_open hsupp hy]
  calc volB * ENNReal.ofReal |u x|
      ≤ ∫⁻ w in ball (0 : Space N) 1,
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖) := hstep1
    _ = ∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ w in ball (0 : Space N) 1, ENNReal.ofReal (‖fderiv ℝ u (x + t • w)‖ * ‖w‖) := hswap1
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Space N,
          (if ‖y - x‖ < t then
            ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖y - x‖) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))
          else 0) := hstep2
    _ = ∫⁻ y : Space N, ∫⁻ t in Ioi (0 : ℝ),
          (if ‖y - x‖ < t then
            ENNReal.ofReal (‖fderiv ℝ u y‖ * ‖y - x‖) * ENNReal.ofReal (t ^ (-((N : ℝ) + 1)))
          else 0) := hswap2
    _ = ENNReal.ofReal (1 / (N : ℝ)) *
          ∫⁻ y in Ω, ENNReal.ofReal ‖fderiv ℝ u y‖ * ENNReal.ofReal (‖y - x‖ ^ (1 - (N : ℝ))) := hstep3

/-! ### Part 4: Ball rearrangement and exact ball kernel integral in ℝ≥0∞ -/

private lemma lintegral_rpow_ball_eq {N : ℕ} (hN : 1 ≤ N) {α R : ℝ}
    (hα0 : 0 < α) (hαN : α < N) (hR : 0 < R) :
    ∫⁻ z in ball (0 : Space N) R, ENNReal.ofReal (‖z‖ ^ (-α)) =
      ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - α) * R ^ ((N : ℝ) - α)) *
        volume (ball (0 : Space N) 1) := by
  set volB : ℝ≥0∞ := volume (ball (0 : Space N) 1)
  have hmeas : AEMeasurable (fun z : Space N => ‖z‖ ^ (-α)) (volume.restrict (ball 0 R)) :=
    (continuous_norm.measurable.pow_const (-α)).aemeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : Space N) R)] (fun z : Space N => ‖z‖ ^ (-α)) :=
    Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg z) _
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict (ball (0 : Space N) R)) hnn hmeas]
  set t₀ : ℝ := R ^ (-α)
  have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos hR _
  have hvol_t : ∀ t : ℝ, 0 < t →
      (volume.restrict (ball (0 : Space N) R)) {z : Space N | t < ‖z‖ ^ (-α)} =
        if t < t₀ then ENNReal.ofReal (R ^ N) * volB
        else ENNReal.ofReal (t ^ (-((N : ℝ) / α))) * volB := by
    intro t ht
    rw [Measure.restrict_apply' measurableSet_ball]
    have hzero_meas : (volume : Measure (Space N)) ({0} : Set (Space N)) = 0 :=
      measure_singleton_space hN 0
    by_cases hlt : t < t₀
    · rw [if_pos hlt]
      have hae : ({z : Space N | t < ‖z‖ ^ (-α)} ∩ ball 0 R : Set (Space N)) =ᵐ[volume]
          ball (0 : Space N) R := by
        have hdiff : ({z : Space N | t < ‖z‖ ^ (-α)} ∩ ball 0 R) ⊆ ball 0 R := inter_subset_right
        have hsub : ball (0 : Space N) R \ ({z : Space N | t < ‖z‖ ^ (-α)} ∩ ball 0 R) ⊆ {0} := by
          intro z hz
          simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_ball_zero_iff, not_and] at hz
          by_contra hz0
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hpow : t₀ < ‖z‖ ^ (-α) := by
            dsimp [t₀]
            rw [Real.rpow_neg hR.le, Real.rpow_neg hz_pos.le]
            exact inv_strictAnti₀ (Real.rpow_pos_of_pos hz_pos α)
              (Real.rpow_lt_rpow hz_pos.le hz.1 hα0)
          exact hz.2 (hlt.trans hpow) hz.1
        refine ae_eq_set.mpr ⟨?_, measure_mono_null hsub hzero_meas⟩
        rw [Set.sdiff_eq_empty.mpr hdiff, measure_empty]
      rw [measure_congr hae, Measure.addHaar_ball_of_pos volume 0 hR, finrank_euclideanSpace_fin]
    · rw [if_neg hlt]
      push Not at hlt
      set ρ : ℝ := t ^ (-(1 / α))
      have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos ht _
      have hρ_le : ρ ≤ R := by
        have h1 : t ^ (-(1 / α)) ≤ t₀ ^ (-(1 / α)) := by
          rw [Real.rpow_neg ht.le, Real.rpow_neg ht₀.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht₀ _) (Real.rpow_le_rpow ht₀.le hlt (by positivity))
        have h2 : t₀ ^ (-(1 / α)) = R := by
          dsimp [t₀]
          rw [← Real.rpow_mul hR.le]
          have : (-α) * -(1 / α) = 1 := by field_simp [hα0.ne']
          rw [this, Real.rpow_one]
        linarith
      have hae : ({z : Space N | t < ‖z‖ ^ (-α)} ∩ ball 0 R : Set (Space N)) =ᵐ[volume]
          ball (0 : Space N) ρ := by
        have hiff : ∀ z : Space N, z ≠ 0 →
            (z ∈ {z : Space N | t < ‖z‖ ^ (-α)} ∩ ball 0 R ↔ z ∈ ball 0 ρ) := by
          intro z hz0
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          simp only [mem_inter_iff, mem_ofPred_eq, mem_ball_zero_iff]
          constructor
          · rintro ⟨htz, _⟩
            have h1 : (‖z‖ ^ (-α)) ^ (-(1 / α)) < t ^ (-(1 / α)) := by
              rw [Real.rpow_neg (Real.rpow_pos_of_pos hz_pos _).le, Real.rpow_neg ht.le]
              exact inv_strictAnti₀ (Real.rpow_pos_of_pos ht _)
                (Real.rpow_lt_rpow ht.le htz (by positivity))
            have h2 : (‖z‖ ^ (-α)) ^ (-(1 / α)) = ‖z‖ := by
              rw [← Real.rpow_mul hz_pos.le]
              have : (-α) * -(1 / α) = 1 := by field_simp [hα0.ne']
              rw [this, Real.rpow_one]
            rwa [h2] at h1
          · intro hzρ
            refine ⟨?_, hzρ.trans_le hρ_le⟩
            have h1 : ρ ^ (-α) < ‖z‖ ^ (-α) := by
              rw [Real.rpow_neg hρ_pos.le, Real.rpow_neg hz_pos.le]
              exact inv_strictAnti₀ (Real.rpow_pos_of_pos hz_pos α)
                (Real.rpow_lt_rpow hz_pos.le hzρ hα0)
            have h2 : ρ ^ (-α) = t := by
              dsimp [ρ]
              rw [← Real.rpow_mul ht.le]
              have : -(1 / α) * (-α) = 1 := by field_simp [hα0.ne']
              rw [this, Real.rpow_one]
            rwa [h2] at h1
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · refine measure_mono_null (fun z hz => ?_) hzero_meas
          by_contra hz0
          exact hz.2 ((hiff z hz0).mp hz.1)
        · refine measure_mono_null (fun z hz => ?_) hzero_meas
          by_contra hz0
          exact hz.2 ((hiff z hz0).mpr hz.1)
      rw [measure_congr hae, Measure.addHaar_ball_of_pos volume 0 hρ_pos, finrank_euclideanSpace_fin]
      congr 2
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hvol_t]
  have hunion : Ioi (0 : ℝ) = Ioo 0 t₀ ∪ Ici t₀ := (Ioo_union_Ici_eq_Ioi ht₀).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) t₀) (Ici t₀) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht2 ht1.2
  rw [hunion, lintegral_union measurableSet_Ici hdisj]
  have hpart1 : (∫⁻ t in Ioo 0 t₀,
        if t < t₀ then ENNReal.ofReal (R ^ N) * volB
        else ENNReal.ofReal (t ^ (-((N : ℝ) / α))) * volB) =
      ENNReal.ofReal (R ^ ((N : ℝ) - α)) * volB := by
    have hcongr : (∫⁻ t in Ioo 0 t₀,
          if t < t₀ then ENNReal.ofReal (R ^ N) * volB
          else ENNReal.ofReal (t ^ (-((N : ℝ) / α))) * volB) =
        ∫⁻ _ in Ioo 0 t₀, ENNReal.ofReal (R ^ N) * volB :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => if_pos ht.2
    rw [hcongr, setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm, ← mul_assoc,
        ← ENNReal.ofReal_mul ht₀.le]
    congr 2
    dsimp [t₀]
    rw [← Real.rpow_natCast R N, ← Real.rpow_add hR]
    congr 1; ring
  have hpart2 : (∫⁻ t in Ici t₀,
        if t < t₀ then ENNReal.ofReal (R ^ N) * volB
        else ENNReal.ofReal (t ^ (-((N : ℝ) / α))) * volB) =
      ENNReal.ofReal (α / ((N : ℝ) - α) * R ^ ((N : ℝ) - α)) * volB := by
    have hcongr : (∫⁻ t in Ici t₀,
          if t < t₀ then ENNReal.ofReal (R ^ N) * volB
          else ENNReal.ofReal (t ^ (-((N : ℝ) / α))) * volB) =
        ∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ (-((N : ℝ) / α))) * volB := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => if_neg (not_lt.mpr ht.le)
    have hmeas_t : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-((N : ℝ) / α)))) := by fun_prop
    rw [hcongr, lintegral_mul_const _ hmeas_t]
    have hlt : -((N : ℝ) / α) < -1 := by
      have h1 : (1 : ℝ) < (N : ℝ) / α := (one_lt_div hα0).mpr hαN
      linarith
    rw [lintegral_Ioi_rpow_of_lt hlt ht₀]
    congr 2
    dsimp [t₀]
    rw [← Real.rpow_mul hR.le]
    have h1 : (-α) * (-((N : ℝ) / α) + 1) = (N : ℝ) - α := by field_simp [hα0.ne']; ring
    have h2 : -((N : ℝ) / α) + 1 = -(((N : ℝ) - α) / α) := by field_simp [hα0.ne']; ring
    rw [h1, h2, neg_div_neg_eq]
    have hNa : (N : ℝ) - α ≠ 0 := by linarith
    field_simp [hα0.ne', hNa]
  rw [hpart1, hpart2, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  have hNa : (N : ℝ) - α ≠ 0 := by linarith
  field_simp [hNa]
  ring

private lemma ball_rearrangement_lintegral {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (Space N)} (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω < ⊤)
    {α : ℝ} (hα0 : 0 < α) (hαN : α < N) (x : Space N) :
    ∫⁻ y in Ω, ENNReal.ofReal (‖y - x‖ ^ (-α)) ≤
      ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - α) *
        (((volume Ω).toReal / (volume (ball (0 : Space N) 1)).toReal) ^ (1 / (N : ℝ))) ^ ((N : ℝ) - α)) *
        volume (ball (0 : Space N) 1) := by
  set volB : ℝ≥0∞ := volume (ball (0 : Space N) 1)
  have hvolB_pos : 0 < volB := volume_ball_pos
  have hvolB_lt : volB < ⊤ := volume_ball_lt_top
  have hvolBR_pos : 0 < volB.toReal := ENNReal.toReal_pos hvolB_pos.ne' hvolB_lt.ne
  have hΩR_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin.ne
  have hN_pos : (0 : ℝ) < N := by positivity
  set R : ℝ := ((volume Ω).toReal / volB.toReal) ^ (1 / (N : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hΩR_pos hvolBR_pos) _
  set B : Set (Space N) := ball x R
  have hvol_eq : volume B = volume Ω := by
    rw [Measure.addHaar_ball_of_pos volume x hR_pos, finrank_euclideanSpace_fin]
    have hRN : R ^ N = (volume Ω).toReal / volB.toReal := by
      dsimp [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hΩR_pos hvolBR_pos).le,
          one_div_mul_cancel hN_pos.ne', Real.rpow_one]
    have hvolB_of : volume (ball (0 : Space N) 1) = ENNReal.ofReal volB.toReal :=
      (ENNReal.ofReal_toReal hvolB_lt.ne).symm
    rw [hRN, hvolB_of, ← ENNReal.ofReal_mul (by positivity),
        div_mul_cancel₀ _ hvolBR_pos.ne', ENNReal.ofReal_toReal hΩ_fin.ne]
  have hB_meas : MeasurableSet B := measurableSet_ball
  -- Split Ω and B on Ω ∩ B
  have hdisj_Ω : Disjoint (Ω ∩ B) (Ω \ B) :=
    Set.disjoint_left.mpr fun y hy1 hy2 => hy2.2 hy1.2
  have hdisj_B : Disjoint (Ω ∩ B) (B \ Ω) :=
    Set.disjoint_left.mpr fun y hy1 hy2 => hy2.2 hy1.1
  have hsplit_Ω : (∫⁻ y in Ω, ENNReal.ofReal (‖y - x‖ ^ (-α))) =
      (∫⁻ y in Ω ∩ B, ENNReal.ofReal (‖y - x‖ ^ (-α))) +
      (∫⁻ y in Ω \ B, ENNReal.ofReal (‖y - x‖ ^ (-α))) := by
    rw [← lintegral_union (hΩ_meas.diff hB_meas) hdisj_Ω, inter_union_sdiff]
  have hsplit_B : (∫⁻ y in B, ENNReal.ofReal (‖y - x‖ ^ (-α))) =
      (∫⁻ y in Ω ∩ B, ENNReal.ofReal (‖y - x‖ ^ (-α))) +
      (∫⁻ y in B \ Ω, ENNReal.ofReal (‖y - x‖ ^ (-α))) := by
    have hunion : (Ω ∩ B) ∪ (B \ Ω) = B := by rw [inter_comm, inter_union_sdiff]
    rw [← lintegral_union (hB_meas.diff hΩ_meas) hdisj_B, hunion]
  have hvol_diff : volume (Ω \ B) = volume (B \ Ω) := by
    have h1 : volume (Ω ∩ B) + volume (Ω \ B) = volume Ω := by
      rw [← measure_union hdisj_Ω (hΩ_meas.diff hB_meas), inter_union_sdiff]
    have h2 : volume (Ω ∩ B) + volume (B \ Ω) = volume B := by
      rw [← measure_union hdisj_B (hB_meas.diff hΩ_meas), inter_comm, inter_union_sdiff]
    have hfin : volume (Ω ∩ B) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hΩ_fin).ne
    exact (ENNReal.add_right_inj hfin).mp (h1.trans (hvol_eq.symm.trans h2.symm))
  have hle_diff : (∫⁻ y in Ω \ B, ENNReal.ofReal (‖y - x‖ ^ (-α))) ≤
      ∫⁻ y in B \ Ω, ENNReal.ofReal (‖y - x‖ ^ (-α)) := by
    have h1 : (∫⁻ y in Ω \ B, ENNReal.ofReal (‖y - x‖ ^ (-α))) ≤
        ENNReal.ofReal (R ^ (-α)) * volume (Ω \ B) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae' (hΩ_meas.diff hB_meas) (Eventually.of_forall fun y hy => ?_)
      have hge : R ≤ ‖y - x‖ := by
        have hnot : y ∉ ball x R := hy.2
        simpa [mem_ball, dist_eq_norm, not_lt] using hnot
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg (hR_pos.le.trans hge), Real.rpow_neg hR_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hR_pos α) (Real.rpow_le_rpow hR_pos.le hge hα0.le)
    have h2 : ENNReal.ofReal (R ^ (-α)) * volume (B \ Ω) ≤
        ∫⁻ y in B \ Ω, ENNReal.ofReal (‖y - x‖ ^ (-α)) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae' (hB_meas.diff hΩ_meas) ?_
      have hne : ∀ᵐ y : Space N ∂volume, y ≠ x := by
        rw [ae_iff]; simpa using measure_singleton_space hN x
      filter_upwards [hne] with y hy_ne hy_mem
      have hy_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
      have hlt : ‖y - x‖ < R := by simpa [B, mem_ball, dist_eq_norm] using hy_mem.1
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hR_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos α) (Real.rpow_le_rpow hy_pos.le hlt.le hα0.le)
    rw [hvol_diff] at h1
    exact h1.trans h2
  have hrearr : (∫⁻ y in Ω, ENNReal.ofReal (‖y - x‖ ^ (-α))) ≤
      ∫⁻ y in B, ENNReal.ofReal (‖y - x‖ ^ (-α)) := by
    rw [hsplit_Ω, hsplit_B]
    exact add_le_add le_rfl hle_diff
  -- Translate B = ball x R to ball 0 R
  have htrans : (∫⁻ y in B, ENNReal.ofReal (‖y - x‖ ^ (-α))) =
      ∫⁻ z in ball (0 : Space N) R, ENNReal.ofReal (‖z‖ ^ (-α)) := by
    have hmp := measurePreserving_add_left (volume : Measure (Space N)) x
    have hmeas_ind : Measurable (B.indicator (fun y : Space N => ENNReal.ofReal (‖y - x‖ ^ (-α)))) :=
      (((continuous_id.sub continuous_const).norm.measurable.pow_const (-α)).ennreal_ofReal).indicator hB_meas
    rw [← lintegral_indicator hB_meas, ← lintegral_indicator measurableSet_ball,
        ← hmp.lintegral_comp hmeas_ind]
    congr 1; ext z
    by_cases hz : z ∈ ball (0 : Space N) R
    · have hzB : x + z ∈ B := by simpa [B, mem_ball, dist_eq_norm] using hz
      simp [Set.indicator, hz, hzB]
    · have hzB : x + z ∉ B := by simpa [B, mem_ball, dist_eq_norm] using hz
      simp [Set.indicator, hz, hzB]
  rw [htrans, lintegral_rpow_ball_eq hN hα0 hαN hR_pos] at hrearr
  exact hrearr

/-! ### Part 5: Young's convolution inequality in ℝ≥0∞ for q ≥ N -/

private lemma young_lintegral {N : ℕ} (hN : 2 ≤ N)
    {μ : Measure (Space N)} [SFinite μ]
    {K : Space N → Space N → ℝ≥0∞} (hK_meas : Measurable (Function.uncurry K))
    (hK_symm : ∀ x y, K x y = K y x)
    {g : Space N → ℝ≥0∞} (hg_meas : Measurable g)
    {q : ℝ} (hq : (N : ℝ) ≤ q)
    {A : ℝ≥0∞}
    (hA : ∀ x, (∫⁻ y, K x y ^ (1 / (1 - 1 / (N : ℝ) + 1 / q)) ∂μ) ^
      (1 - 1 / (N : ℝ) + 1 / q) ≤ A) :
    (∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ q ∂μ) ^ (1 / q) ≤
      A * (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (1 / (N : ℝ)) := by
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hq_pos : 0 < q := lt_of_lt_of_le hN_pos hq
  have hq_gt1 : 1 < q := lt_of_lt_of_le hN_gt1 hq
  set inv_r : ℝ := 1 - 1 / (N : ℝ) + 1 / q
  have hinv_r_pos : 0 < inv_r := by
    dsimp [inv_r]
    have h1 : 1 / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hN_gt1
    have h2 : 0 < 1 / q := by positivity
    linarith
  have hinv_r_le1 : inv_r ≤ 1 := by
    dsimp [inv_r]
    have : 1 / q ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos hq
    linarith
  set r : ℝ := 1 / inv_r
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_ge1 : 1 ≤ r := by dsimp [r]; exact (one_le_div hinv_r_pos).mpr hinv_r_le1
  have hr_inv : 1 / r = inv_r := by dsimp [r]; rw [one_div_one_div]
  have hA_r : ∀ x, ∫⁻ y, K x y ^ r ∂μ ≤ A ^ r := fun x => by
    have h1 := ENNReal.rpow_le_rpow (hA x) hr_pos.le
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hinv_r_pos.ne', ENNReal.rpow_one] at h1
  -- Pointwise bound on ∫⁻ y, K x y * g y ∂μ
  have hpt : ∀ x : Space N,
      (∫⁻ y, K x y * g y ∂μ) ^ q ≤
        (∫⁻ y, K x y ^ r * g y ^ (N : ℝ) ∂μ) *
          A ^ (q - r) * (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ) - 1) := by
    intro x
    have hKx_meas : Measurable (K x) := hK_meas.comp (measurable_const.prodMk measurable_id)
    rcases eq_or_lt_of_le hq with rfl | hq_gt
    · -- Case q = N, so inv_r = 1 and r = 1
      have hinv1 : inv_r = 1 := by dsimp [inv_r]; ring
      have hr1 : r = 1 := by dsimp [r]; rw [hinv1, div_one]
      have hconj : (N : ℝ).HolderConjugate ((N : ℝ) / ((N : ℝ) - 1)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨hN_gt1, ?_⟩
        have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hN_pos.ne', hN1]; ring
      have hrew : (fun y => K x y * g y) =
          (fun y => (K x y ^ (1 / (N : ℝ)) * g y) * (K x y ^ (1 - 1 / (N : ℝ)))) := by
        ext y
        calc K x y * g y = (K x y ^ (1 : ℝ)) * g y := by rw [ENNReal.rpow_one]
          _ = (K x y ^ (1 / (N : ℝ) + (1 - 1 / (N : ℝ)))) * g y := by congr 2; ring
          _ = (K x y ^ (1 / (N : ℝ)) * K x y ^ (1 - 1 / (N : ℝ))) * g y := by
              rw [ENNReal.rpow_add_of_nonneg (1 / (N : ℝ)) (1 - 1 / (N : ℝ)) (by positivity) (by
                have : 1 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hN_gt1.le; linarith)]
          _ = (K x y ^ (1 / (N : ℝ)) * g y) * (K x y ^ (1 - 1 / (N : ℝ))) := by ring
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
        (f := fun y => K x y ^ (1 / (N : ℝ)) * g y)
        (g := fun y => K x y ^ (1 - 1 / (N : ℝ)))
        ((hKx_meas.pow_const (1 / (N : ℝ))).mul hg_meas).aemeasurable
        (hKx_meas.pow_const (1 - 1 / (N : ℝ))).aemeasurable
      have hsimp1 : (∫⁻ y, (K x y ^ (1 / (N : ℝ)) * g y) ^ (N : ℝ) ∂μ) =
          ∫⁻ y, K x y * g y ^ (N : ℝ) ∂μ := by
        congr 1; ext y
        rw [ENNReal.mul_rpow_of_nonneg _ _ hN_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hN_pos.ne', ENNReal.rpow_one]
      have hsimp2 : (∫⁻ y, (K x y ^ (1 - 1 / (N : ℝ))) ^ ((N : ℝ) / ((N : ℝ) - 1)) ∂μ) =
          ∫⁻ y, K x y ∂μ := by
        congr 1; ext y
        rw [← ENNReal.rpow_mul]
        have hexp : (1 - 1 / (N : ℝ)) * ((N : ℝ) / ((N : ℝ) - 1)) = 1 := by
          have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hN_pos.ne', hN1]
        rw [hexp, ENNReal.rpow_one]
      have hpow1 : (∫⁻ y, K x y * g y ∂μ) ≤
          (∫⁻ y, K x y * g y ^ (N : ℝ) ∂μ) ^ (1 / (N : ℝ)) *
            (∫⁻ y, K x y ∂μ) ^ (1 - 1 / (N : ℝ)) := by
        have h1d : 1 / ((N : ℝ) / ((N : ℝ) - 1)) = 1 - 1 / (N : ℝ) := by
          have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hN_pos.ne', hN1]
        rw [hrew]
        simpa only [Pi.mul_apply, hsimp1, hsimp2, h1d] using hhold
      have hpowN := ENNReal.rpow_le_rpow hpow1 hN_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hN_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hN_pos.ne', ENNReal.rpow_one] at hpowN
      have hexpA : (1 - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) - 1 := by
        field_simp [hN_pos.ne']
      rw [hexpA] at hpowN
      have hAK : (∫⁻ y, K x y ∂μ) ≤ A := by
        have := hA_r x
        simpa [hr1] using this
      have hpowA : (∫⁻ y, K x y ∂μ) ^ ((N : ℝ) - 1) ≤ A ^ ((N : ℝ) - 1) :=
        ENNReal.rpow_le_rpow hAK (by linarith)
      simp only [hr1, ENNReal.rpow_one, div_self hN_pos.ne', sub_self, ENNReal.rpow_zero, mul_one]
      exact hpowN.trans (by gcongr)
    · -- Case q > N: two-step Hölder
      have hinv_r_lt1 : inv_r < 1 := by
        dsimp [inv_r]
        have : 1 / q < 1 / (N : ℝ) := one_div_lt_one_div_of_lt hN_pos hq_gt
        linarith
      have hr_gt1 : 1 < r := by dsimp [r]; exact (one_lt_div hinv_r_pos).mpr hinv_r_lt1
      have hr_lt_q : r < q := by
        have h1 : 1 / q < inv_r := by
          dsimp [inv_r]
          have : 0 < 1 - 1 / (N : ℝ) := by
            have : 1 / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hN_gt1
            linarith
          linarith
        dsimp [r]
        exact (div_lt_iff₀ hinv_r_pos).mpr (by
          have := (div_lt_iff₀ hq_pos).mp h1; linarith)
      set p3 : ℝ := 1 / (1 / (N : ℝ) - 1 / q)
      have hp3_denom : 0 < 1 / (N : ℝ) - 1 / q := by
        have : 1 / q < 1 / (N : ℝ) := one_div_lt_one_div_of_lt hN_pos hq_gt
        linarith
      have hconj1 : r.HolderConjugate p3 := by
        rw [Real.holderConjugate_iff]
        refine ⟨hr_gt1, ?_⟩
        dsimp [r, p3, inv_r]
        simp only [one_div, inv_inv]
        ring
      -- First Hölder with (r, p3): K * g = (K * g^(N/q)) * g^(1 - N/q)
      have hNq_pos : 0 < (N : ℝ) / q := div_pos hN_pos hq_pos
      have hNq_lt1 : (N : ℝ) / q < 1 := (div_lt_one hq_pos).mpr hq_gt
      have hrew1 : (fun y => K x y * g y) =
          (fun y => (K x y * g y ^ ((N : ℝ) / q)) * (g y ^ (1 - (N : ℝ) / q))) := by
        ext y
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg ((N : ℝ) / q) (1 - (N : ℝ) / q) hNq_pos.le (by linarith),
            add_sub_cancel, ENNReal.rpow_one]
      have hhold1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj1
        (f := fun y => K x y * g y ^ ((N : ℝ) / q))
        (g := fun y => g y ^ (1 - (N : ℝ) / q))
        (hKx_meas.mul (hg_meas.pow_const ((N : ℝ) / q))).aemeasurable
        (hg_meas.pow_const (1 - (N : ℝ) / q)).aemeasurable
      have hsimp_g : (∫⁻ y, (g y ^ (1 - (N : ℝ) / q)) ^ p3 ∂μ) = ∫⁻ y, g y ^ (N : ℝ) ∂μ := by
        congr 1; ext y
        rw [← ENNReal.rpow_mul]
        have hexp : (1 - (N : ℝ) / q) * p3 = (N : ℝ) := by
          dsimp [p3]
          field_simp [hN_pos.ne', hq_pos.ne', hp3_denom.ne']
        rw [hexp]
      -- Second Hölder with (q/r, q/(q-r)) on ∫⁻ y, (K x y * g y ^ (N/q)) ^ r ∂μ
      have hconj2 : (q / r).HolderConjugate (q / (q - r)) := by
        rw [Real.holderConjugate_iff]
        have hqr : 0 < q - r := by linarith
        refine ⟨(one_lt_div hr_pos).mpr hr_lt_q, ?_⟩
        field_simp [hq_pos.ne', hr_pos.ne', hqr.ne']
        ring
      have hrew2 : (fun y => (K x y * g y ^ ((N : ℝ) / q)) ^ r) =
          (fun y => ((K x y ^ r * g y ^ (N : ℝ)) ^ (r / q)) * ((K x y ^ r) ^ (1 - r / q))) := by
        ext y
        have hrq0 : 0 ≤ r / q := by positivity
        have hrq1 : 0 ≤ 1 - r / q := by
          have : r / q ≤ 1 := (div_le_one hq_pos).mpr hr_lt_q.le
          linarith
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ hrq0,
            mul_comm ((K x y ^ r) ^ (r / q)), mul_assoc,
            ← ENNReal.rpow_add_of_nonneg (r / q) (1 - r / q) hrq0 hrq1, add_sub_cancel, ENNReal.rpow_one,
            mul_comm, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2; ring
      have hhold2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj2
        (f := fun y => (K x y ^ r * g y ^ (N : ℝ)) ^ (r / q))
        (g := fun y => (K x y ^ r) ^ (1 - r / q))
        (((hKx_meas.pow_const r).mul (hg_meas.pow_const (N : ℝ))).pow_const (r / q)).aemeasurable
        ((hKx_meas.pow_const r).pow_const (1 - r / q)).aemeasurable
      have hsimp2a : (∫⁻ y, ((K x y ^ r * g y ^ (N : ℝ)) ^ (r / q)) ^ (q / r) ∂μ) =
          ∫⁻ y, K x y ^ r * g y ^ (N : ℝ) ∂μ := by
        congr 1; ext y
        rw [← ENNReal.rpow_mul]
        have : r / q * (q / r) = 1 := by field_simp [hr_pos.ne', hq_pos.ne']
        rw [this, ENNReal.rpow_one]
      have hsimp2b : (∫⁻ y, ((K x y ^ r) ^ (1 - r / q)) ^ (q / (q - r)) ∂μ) =
          ∫⁻ y, K x y ^ r ∂μ := by
        congr 1; ext y
        rw [← ENNReal.rpow_mul]
        have hqr : q - r ≠ 0 := by linarith
        have : (1 - r / q) * (q / (q - r)) = 1 := by field_simp [hq_pos.ne', hqr]
        rw [this, ENNReal.rpow_one]
      have hstep2 : (∫⁻ y, (K x y * g y ^ ((N : ℝ) / q)) ^ r ∂μ) ≤
          (∫⁻ y, K x y ^ r * g y ^ (N : ℝ) ∂μ) ^ (r / q) *
            (∫⁻ y, K x y ^ r ∂μ) ^ ((q - r) / q) := by
        have h1 : 1 / (q / r) = r / q := one_div_div q r
        have h2 : 1 / (q / (q - r)) = (q - r) / q := one_div_div q (q - r)
        rw [hrew2]
        simpa only [Pi.mul_apply, hsimp2a, hsimp2b, h1, h2] using hhold2
      -- Combine hhold1 and hstep2 and raise to power q
      have hcomb : (∫⁻ y, K x y * g y ∂μ) ≤
          ((∫⁻ y, K x y ^ r * g y ^ (N : ℝ) ∂μ) ^ (r / q) *
            (∫⁻ y, K x y ^ r ∂μ) ^ ((q - r) / q)) ^ (1 / r) *
          (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (1 / p3) := by
        rw [hrew1]
        have h1 : (∫⁻ y, (K x y * g y ^ ((N : ℝ) / q)) * (g y ^ (1 - (N : ℝ) / q)) ∂μ) ≤
            (∫⁻ y, (K x y * g y ^ ((N : ℝ) / q)) ^ r ∂μ) ^ (1 / r) *
            (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (1 / p3) := by
          simpa only [Pi.mul_apply, hsimp_g] using hhold1
        have h2 : (∫⁻ y, (K x y * g y ^ ((N : ℝ) / q)) ^ r ∂μ) ^ (1 / r) ≤
            ((∫⁻ y, K x y ^ r * g y ^ (N : ℝ) ∂μ) ^ (r / q) *
              (∫⁻ y, K x y ^ r ∂μ) ^ ((q - r) / q)) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hstep2 (by positivity)
        exact h1.trans (by gcongr)
      have hcomb_q := ENNReal.rpow_le_rpow hcomb hq_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hcomb_q
      have he1 : r / q * (1 / r * q) = 1 := by field_simp [hr_pos.ne', hq_pos.ne']
      have he2 : (q - r) / q * (1 / r * q) = (q - r) / r := by field_simp [hr_pos.ne', hq_pos.ne']
      have he3 : 1 / p3 * q = q / (N : ℝ) - 1 := by
        dsimp [p3]; rw [one_div_one_div]; field_simp [hN_pos.ne', hq_pos.ne']
      rw [he1, ENNReal.rpow_one, he2, he3] at hcomb_q
      have hAK : (∫⁻ y, K x y ^ r ∂μ) ^ ((q - r) / r) ≤ A ^ (q - r) := by
        have h1 := ENNReal.rpow_le_rpow (hA_r x) (show 0 ≤ (q - r) / r by
          exact div_nonneg (by linarith) hr_pos.le)
        rwa [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr_pos.ne'] at h1
      exact hcomb_q.trans (by gcongr)
  -- Integrate hpt over x and swap by Tonelli
  have hint_x : (∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ q ∂μ) ≤
      (∫⁻ x, ∫⁻ y, K x y ^ r * g y ^ (N : ℝ) ∂μ ∂μ) *
        A ^ (q - r) * (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ) - 1) := by
    have h1 : (∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ q ∂μ) ≤
        ∫⁻ x, (∫⁻ y, K x y ^ r * g y ^ (N : ℝ) ∂μ) *
          (A ^ (q - r) * (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ) - 1)) ∂μ :=
      lintegral_mono fun x => by simpa [mul_assoc] using hpt x
    have hmeas_inner : Measurable (fun x : Space N => ∫⁻ y, K x y ^ r * g y ^ (N : ℝ) ∂μ) :=
      Measurable.lintegral_prod_right'
        ((hK_meas.pow_const r).mul ((hg_meas.comp measurable_snd).pow_const (N : ℝ)))
    rw [lintegral_mul_const _ hmeas_inner] at h1
    simpa [mul_assoc] using h1
  have htonelli : (∫⁻ x, ∫⁻ y, K x y ^ r * g y ^ (N : ℝ) ∂μ ∂μ) ≤
      A ^ r * ∫⁻ y, g y ^ (N : ℝ) ∂μ := by
    have hmeas_p : Measurable (fun p : Space N × Space N => K p.1 p.2 ^ r * g p.2 ^ (N : ℝ)) :=
      (hK_meas.pow_const r).mul ((hg_meas.comp measurable_snd).pow_const (N : ℝ))
    rw [lintegral_lintegral_swap hmeas_p.aemeasurable]
    have hbound : ∀ y, (∫⁻ x, K x y ^ r * g y ^ (N : ℝ) ∂μ) ≤ A ^ r * g y ^ (N : ℝ) := fun y => by
      have hKy_meas : Measurable (fun x => K x y) :=
        hK_meas.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_mul_const _ (hKy_meas.pow_const r)]
      have hsymm_int : (∫⁻ x, K x y ^ r ∂μ) = ∫⁻ x, K y x ^ r ∂μ := by
        congr 1; ext x; rw [hK_symm]
      rw [hsymm_int]
      have hAy := hA_r y
      gcongr
    calc ∫⁻ y, ∫⁻ x, K x y ^ r * g y ^ (N : ℝ) ∂μ ∂μ
        ≤ ∫⁻ y, A ^ r * g y ^ (N : ℝ) ∂μ := lintegral_mono hbound
      _ = A ^ r * ∫⁻ y, g y ^ (N : ℝ) ∂μ := lintegral_const_mul _ (hg_meas.pow_const (N : ℝ))
  have htotal : (∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ q ∂μ) ≤
      A ^ q * (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ)) := by
    have h1 : (∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ q ∂μ) ≤
        (A ^ r * ∫⁻ y, g y ^ (N : ℝ) ∂μ) * A ^ (q - r) *
          (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ) - 1) :=
      hint_x.trans (by gcongr)
    have hA_comb : A ^ r * A ^ (q - r) = A ^ q := by
      have hqr : 0 ≤ q - r := by
        have h1 : 1 / q ≤ inv_r := by
          dsimp [inv_r]
          have : 1 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hN_gt1.le
          linarith
        have h2 : r ≤ q := by
          dsimp [r]
          exact (div_le_iff₀ hinv_r_pos).mpr (by have := (div_le_iff₀ hq_pos).mp h1; linarith)
        linarith
      rw [← ENNReal.rpow_add_of_nonneg r (q - r) hr_pos.le hqr, add_sub_cancel]
    have hg_comb : (∫⁻ y, g y ^ (N : ℝ) ∂μ) *
        (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ) - 1) =
        (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ)) := by
      have hge : 1 ≤ q / (N : ℝ) := (one_le_div hN_pos).mpr hq
      conv_lhs => arg 1; rw [← ENNReal.rpow_one (∫⁻ y, g y ^ (N : ℝ) ∂μ)]
      rw [← ENNReal.rpow_add_of_nonneg 1 (q / (N : ℝ) - 1) zero_le_one (by linarith), add_sub_cancel]
    calc (∫⁻ x, (∫⁻ y, K x y * g y ∂μ) ^ q ∂μ)
        ≤ (A ^ r * ∫⁻ y, g y ^ (N : ℝ) ∂μ) * A ^ (q - r) *
            (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ) - 1) := h1
      _ = (A ^ r * A ^ (q - r)) *
            ((∫⁻ y, g y ^ (N : ℝ) ∂μ) * (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ) - 1)) := by ring
      _ = A ^ q * (∫⁻ y, g y ^ (N : ℝ) ∂μ) ^ (q / (N : ℝ)) := by rw [hA_comb, hg_comb]
  have hfinal := ENNReal.rpow_le_rpow htotal (show 0 ≤ 1 / q by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hfinal
  have hqN : q / (N : ℝ) * (1 / q) = 1 / (N : ℝ) := by field_simp [hq_pos.ne', hN_pos.ne']
  rwa [hqN] at hfinal

/-! ### Part 6: Assemble the full theorem for all N ≥ 1 and q > 1 -/

private lemma rpow_inv_self_le_exp_one {q : ℝ} (hq : 0 < q) :
    q ^ (1 / q) ≤ Real.exp 1 := by
  rw [Real.rpow_def_of_pos hq]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos hq]
  rw [mul_one_div]
  exact div_le_one_of_le₀ hlog hq.le

private lemma case_ge_two_ge_N {N : ℕ} (hN : 2 ≤ N)
    {Ω : Set (Space N)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {q : ℝ} (hq : (N : ℝ) ≤ q)
    {u : Space N → ℝ} (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u) (hu_supp : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Ω) :
    (∫ x in Ω, |u x| ^ q) ^ (1 / q) ≤
      ((Real.exp 1 / (N : ℝ)) * (volume (ball (0 : Space N) 1)).toReal ^ (-(1 / (N : ℝ)))) *
        (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) *
        (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hq_pos : 0 < q := lt_of_lt_of_le hN_pos hq
  set volB : ℝ≥0∞ := volume (ball (0 : Space N) 1)
  have hvolB_pos : 0 < volB := volume_ball_pos
  have hvolB_lt : volB < ⊤ := volume_ball_lt_top
  set volBR : ℝ := volB.toReal
  have hvolBR_pos : 0 < volBR := ENNReal.toReal_pos hvolB_pos.ne' hvolB_lt.ne
  set C₀ : ℝ := (Real.exp 1 / (N : ℝ)) * volBR ^ (-(1 / (N : ℝ)))
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp only [Measure.restrict_empty, integral_zero_measure]
    rw [Real.zero_rpow (by positivity)]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC₀_pos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (Real.rpow_nonneg hq_pos.le _)) (Real.rpow_nonneg le_rfl _)
  have hΩ_pos : 0 < volume Ω := hΩ_open.measure_pos volume hΩ_ne
  have hΩ_fin : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  have hΩR_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin.ne
  set inv_r : ℝ := 1 - 1 / (N : ℝ) + 1 / q
  have hinv_r_pos : 0 < inv_r := by
    dsimp [inv_r]
    have : 1 / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hN_gt1
    have : 0 < 1 / q := by positivity
    linarith
  have hinv_r_le1 : inv_r ≤ 1 := by
    dsimp [inv_r]
    have : 1 / q ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos hq
    linarith
  set r : ℝ := 1 / inv_r
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_ge1 : 1 ≤ r := by dsimp [r]; exact (one_le_div hinv_r_pos).mpr hinv_r_le1
  set α : ℝ := ((N : ℝ) - 1) * r
  have hα_pos : 0 < α := by dsimp [α]; exact mul_pos (by linarith) hr_pos
  have hNa_eq : (N : ℝ) - α = (N : ℝ) * r / q := by
    dsimp [α, r]
    have h1 : (N : ℝ) - ((N : ℝ) - 1) * (1 / inv_r) = ((N : ℝ) * inv_r - ((N : ℝ) - 1)) / inv_r := by
      field_simp [hinv_r_pos.ne']
    have h2 : (N : ℝ) * inv_r - ((N : ℝ) - 1) = (N : ℝ) / q := by
      dsimp [inv_r]; field_simp [hN_pos.ne', hq_pos.ne']; ring
    rw [h1, h2]
    field_simp [hinv_r_pos.ne', hq_pos.ne']
  have hα_lt_N : α < N := by
    have : 0 < (N : ℝ) - α := by rw [hNa_eq]; positivity
    linarith
  set R : ℝ := ((volume Ω).toReal / volBR) ^ (1 / (N : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hΩR_pos hvolBR_pos) _
  set A : ℝ≥0∞ := (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) - α) * R ^ ((N : ℝ) - α)) * volB) ^ inv_r
  set K : Space N → Space N → ℝ≥0∞ := fun x y => ENNReal.ofReal (‖y - x‖ ^ (1 - (N : ℝ)))
  set g : Space N → ℝ≥0∞ := fun y => ENNReal.ofReal ‖fderiv ℝ u y‖
  have hK_meas : Measurable (Function.uncurry K) :=
    (((continuous_snd.sub continuous_fst).norm.measurable.pow_const (1 - (N : ℝ))).ennreal_ofReal)
  have hK_symm : ∀ x y, K x y = K y x := fun x y => by
    dsimp [K]; rw [norm_sub_rev]
  have hg_meas : Measurable g :=
    (hu_smooth.continuous_fderiv (by simp)).norm.measurable.ennreal_ofReal
  have hA_bound : ∀ x : Space N,
      (∫⁻ y in Ω, K x y ^ r) ^ inv_r ≤ A := fun x => by
    refine ENNReal.rpow_le_rpow ?_ hinv_r_pos.le
    have hKpow : (fun y => K x y ^ r) = fun y => ENNReal.ofReal (‖y - x‖ ^ (-α)) := by
      ext y
      dsimp [K]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hr_pos.le,
          ← Real.rpow_mul (norm_nonneg _)]
      congr 2; dsimp [α]; ring
    rw [hKpow]
    exact ball_rearrangement_lintegral hN1 hΩ_open.measurableSet hΩ_pos hΩ_fin hα_pos hα_lt_N x
  have hyoung := young_lintegral hN hK_meas hK_symm hg_meas hq hA_bound
  -- Pointwise Riesz potential bound
  have hriesz : ∀ x : Space N,
      ENNReal.ofReal |u x| ≤
        ENNReal.ofReal (1 / ((N : ℝ) * volBR)) * ∫⁻ y in Ω, K x y * g y := by
    intro x
    have hr1 := riesz_potential_lintegral hN hΩ_open hu_smooth hu_supp hsupp x
    have hcomm : (∫⁻ y in Ω, ENNReal.ofReal ‖fderiv ℝ u y‖ * ENNReal.ofReal (‖y - x‖ ^ (1 - (N : ℝ)))) =
        ∫⁻ y in Ω, K x y * g y := by
      congr 1; ext y; dsimp [K, g]; ring
    rw [hcomm] at hr1
    have hmul : ENNReal.ofReal volBR⁻¹ * (volB * ENNReal.ofReal |u x|) ≤
        ENNReal.ofReal volBR⁻¹ * (ENNReal.ofReal (1 / (N : ℝ)) * ∫⁻ y in Ω, K x y * g y) := by
      gcongr
    have hcancel : ENNReal.ofReal volBR⁻¹ * volB = 1 := by
      have hvolB_of : volB = ENNReal.ofReal volBR := (ENNReal.ofReal_toReal hvolB_lt.ne).symm
      rw [hvolB_of, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ hvolBR_pos.ne', ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hmul
    have hfrac : volBR⁻¹ * (1 / (N : ℝ)) = 1 / ((N : ℝ) * volBR) := by field_simp [hN_pos.ne', hvolBR_pos.ne']
    rwa [hfrac] at hmul
  -- Integrate Riesz bound in L^q(Ω)
  have hLq : (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ q)) ^ (1 / q) ≤
      ENNReal.ofReal (1 / ((N : ℝ) * volBR)) * A *
        (∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ (N : ℝ))) ^ (1 / (N : ℝ)) := by
    have hstep1 : (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ q)) ≤
        ENNReal.ofReal (1 / ((N : ℝ) * volBR)) ^ q * ∫⁻ x in Ω, (∫⁻ y in Ω, K x y * g y) ^ q := by
      have hmeas_q : Measurable (fun x : Space N => (∫⁻ y in Ω, K x y * g y) ^ q) :=
        Measurable.pow_const
          (Measurable.lintegral_prod_right' (hK_meas.mul (hg_meas.comp measurable_snd))) q
      rw [← lintegral_const_mul _ hmeas_q]
      refine lintegral_mono fun x => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
          ← ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      exact ENNReal.rpow_le_rpow (hriesz x) hq_pos.le
    have hstep2 := ENNReal.rpow_le_rpow hstep1 (show 0 ≤ 1 / q by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hstep2
    have hg_rew : (∫⁻ y in Ω, g y ^ (N : ℝ)) =
        ∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ (N : ℝ)) := by
      congr 1; ext y; dsimp [g]
      exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hN_pos.le
    rw [hg_rew] at hyoung
    calc (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ q)) ^ (1 / q)
        ≤ ENNReal.ofReal (1 / ((N : ℝ) * volBR)) * (∫⁻ x in Ω, (∫⁻ y in Ω, K x y * g y) ^ q) ^ (1 / q) :=
          hstep2
      _ ≤ ENNReal.ofReal (1 / ((N : ℝ) * volBR)) *
            (A * (∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ (N : ℝ))) ^ (1 / (N : ℝ))) := by
          gcongr
      _ = ENNReal.ofReal (1 / ((N : ℝ) * volBR)) * A *
            (∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ (N : ℝ))) ^ (1 / (N : ℝ)) := by ring
  -- Simplify ENNReal.ofReal (1 / (N * volBR)) * A ≤ ENNReal.ofReal (C₀ * |Ω|^(1/q) * q^(1 - 1/N))
  have hconst_le : ENNReal.ofReal (1 / ((N : ℝ) * volBR)) * A ≤
      ENNReal.ofReal (C₀ * (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ))) := by
    have hA_eq : A = ENNReal.ofReal (((N : ℝ) / ((N : ℝ) - α) * R ^ ((N : ℝ) - α) * volBR) ^ inv_r) := by
      dsimp [A]
      have hvolB_of : volB = ENNReal.ofReal volBR := (ENNReal.ofReal_toReal hvolB_lt.ne).symm
      rw [hvolB_of, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hinv_r_pos.le]
    rw [hA_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hratio : (N : ℝ) / ((N : ℝ) - α) ≤ q := by
      rw [hNa_eq]
      have h1 : (N : ℝ) / ((N : ℝ) * r / q) = q / r := by
        field_simp [hN_pos.ne', hr_pos.ne', hq_pos.ne']
      rw [h1]
      exact div_le_self hq_pos.le hr_ge1
    have hq_pow : q ^ inv_r ≤ Real.exp 1 * q ^ (1 - 1 / (N : ℝ)) := by
      dsimp [inv_r]
      rw [Real.rpow_add hq_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (rpow_inv_self_le_exp_one hq_pos)
        (Real.rpow_nonneg hq_pos.le _)
    have hR_pow : (R ^ ((N : ℝ) - α)) ^ inv_r = ((volume Ω).toReal / volBR) ^ (1 / q) := by
      dsimp [R]
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 1
      rw [hNa_eq]
      dsimp [r]
      field_simp [hN_pos.ne', hq_pos.ne', hinv_r_pos.ne']
    have hvolB_pow : (1 / ((N : ℝ) * volBR)) * ((1 / volBR) ^ (1 / q) * volBR ^ inv_r) =
        (1 / (N : ℝ)) * volBR ^ (-(1 / (N : ℝ))) := by
      have h1d : (1 / volBR) ^ (1 / q) = volBR ^ (-(1 / q)) := by
        rw [Real.div_rpow zero_le_one hvolBR_pos.le, Real.one_rpow, one_div, Real.rpow_neg hvolBR_pos.le]
      rw [h1d, ← Real.rpow_add hvolBR_pos]
      have hexp1 : -(1 / q) + inv_r = 1 - 1 / (N : ℝ) := by dsimp [inv_r]; ring
      rw [hexp1]
      have h1 : 1 / ((N : ℝ) * volBR) = (1 / (N : ℝ)) * volBR ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]; field_simp [hN_pos.ne', hvolBR_pos.ne']
      rw [h1, mul_assoc, ← Real.rpow_add hvolBR_pos]
      congr 2; ring
    calc 1 / ((N : ℝ) * volBR) * ((N : ℝ) / ((N : ℝ) - α) * R ^ ((N : ℝ) - α) * volBR) ^ inv_r
        = 1 / ((N : ℝ) * volBR) * (((N : ℝ) / ((N : ℝ) - α)) ^ inv_r *
            ((R ^ ((N : ℝ) - α)) ^ inv_r * volBR ^ inv_r)) := by
          rw [Real.mul_rpow (by positivity) hvolBR_pos.le,
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hR_pos.le _), mul_assoc]
      _ ≤ 1 / ((N : ℝ) * volBR) * (q ^ inv_r * (((volume Ω).toReal / volBR) ^ (1 / q) * volBR ^ inv_r)) := by
          rw [hR_pow]
          have h1 : ((N : ℝ) / ((N : ℝ) - α)) ^ inv_r ≤ q ^ inv_r :=
            Real.rpow_le_rpow (by positivity) hratio hinv_r_pos.le
          gcongr
      _ ≤ 1 / ((N : ℝ) * volBR) * ((Real.exp 1 * q ^ (1 - 1 / (N : ℝ))) *
            (((volume Ω).toReal ^ (1 / q) * (1 / volBR) ^ (1 / q)) * volBR ^ inv_r)) := by
          have hdiv : ((volume Ω).toReal / volBR) ^ (1 / q) =
              (volume Ω).toReal ^ (1 / q) * (1 / volBR) ^ (1 / q) := by
            rw [div_eq_mul_one_div, Real.mul_rpow hΩR_pos.le (by positivity)]
          rw [hdiv]
          gcongr
      _ = Real.exp 1 * (1 / ((N : ℝ) * volBR) * ((1 / volBR) ^ (1 / q) * volBR ^ inv_r)) *
            (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) := by ring
      _ = C₀ * (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) := by
          rw [hvolB_pow]; dsimp [C₀]; ring
  -- Convert back from ℝ≥0∞ to ℝ
  have huq_int : IntegrableOn (fun x : Space N => |u x| ^ q) Ω volume := by
    have hc : Continuous (fun x : Space N => |u x| ^ q) :=
      (hu_smooth.continuous.abs).rpow_const fun _ => Or.inr hq_pos.le
    exact (hc.integrable_of_hasCompactSupport
      (hu_supp.abs.comp_left (g := fun y : ℝ => y ^ q) (Real.zero_rpow hq_pos.ne'))).integrableOn
  have hfdN_int : IntegrableOn (fun x : Space N => ‖fderiv ℝ u x‖ ^ (N : ℝ)) Ω volume := by
    have hc : Continuous (fun x : Space N => ‖fderiv ℝ u x‖ ^ (N : ℝ)) :=
      ((hu_smooth.continuous_fderiv (by simp)).norm).rpow_const fun _ => Or.inr hN_pos.le
    exact (hc.integrable_of_hasCompactSupport
      ((hasCompactSupport_fderiv hu_supp).norm.comp_left (g := fun y : ℝ => y ^ (N : ℝ))
        (Real.zero_rpow hN_pos.ne'))).integrableOn
  have hlhs_eq : (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ q)) ^ (1 / q) =
      ENNReal.ofReal ((∫ x in Ω, |u x| ^ q) ^ (1 / q)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal huq_int
          (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  have hrhs_eq : (∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ (N : ℝ))) ^ (1 / (N : ℝ)) =
      ENNReal.ofReal ((∫ y in Ω, ‖fderiv ℝ u y‖ ^ (N : ℝ)) ^ (1 / (N : ℝ))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfdN_int
          (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]
  have hfinal : (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ q)) ^ (1 / q) ≤
      ENNReal.ofReal (C₀ * (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ))) *
        (∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ (N : ℝ))) ^ (1 / (N : ℝ)) :=
    hLq.trans (by gcongr)
  rw [hlhs_eq, hrhs_eq, ← ENNReal.ofReal_mul (by positivity)] at hfinal
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal

private lemma case_ge_two {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ Ω : Set (Space N), IsOpen Ω → Bornology.IsBounded Ω →
        ∀ q : ℝ, 1 < q →
          ∀ u : Space N → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
            tsupport u ⊆ Ω →
              (∫ x in Ω, |u x| ^ q) ^ (1 / q) ≤
                C * (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) *
                  (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ)) := by
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < N := by linarith
  set volB : ℝ≥0∞ := volume (ball (0 : Space N) 1)
  have hvolB_pos : 0 < volB := volume_ball_pos
  have hvolB_lt : volB < ⊤ := volume_ball_lt_top
  set volBR : ℝ := volB.toReal
  have hvolBR_pos : 0 < volBR := ENNReal.toReal_pos hvolB_pos.ne' hvolB_lt.ne
  set C₀ : ℝ := (Real.exp 1 / (N : ℝ)) * volBR ^ (-(1 / (N : ℝ)))
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  set C : ℝ := C₀ * (N : ℝ) ^ (1 - 1 / (N : ℝ))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun Ω hΩ_open hΩ_bdd q hq u hu_smooth hu_supp hsupp => ?_⟩
  by_cases hqN : (N : ℝ) ≤ q
  · have h1 := case_ge_two_ge_N hN hΩ_open hΩ_bdd hqN hu_smooth hu_supp hsupp
    have hC_ge : C₀ ≤ C := by
      dsimp [C]
      have hNpow : 1 ≤ (N : ℝ) ^ (1 - 1 / (N : ℝ)) :=
        Real.one_le_rpow hN_gt1.le (by
          have : 1 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hN_gt1.le; linarith)
      nlinarith
    have hnonneg : 0 ≤ (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) *
        (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)
    calc (∫ x in Ω, |u x| ^ q) ^ (1 / q)
        ≤ C₀ * ((volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) *
            (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ))) := by
          dsimp [C₀, volBR, volB]; linarith
      _ ≤ C * ((volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) *
            (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hC_ge hnonneg
      _ = C * (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) *
            (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ)) := by ring
  · push Not at hqN
    have hq_pos : 0 < q := by linarith
    rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
    · simp only [Measure.restrict_empty, integral_zero_measure]
      rw [Real.zero_rpow (by positivity)]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Real.rpow_nonneg hq_pos.le _)) (Real.rpow_nonneg le_rfl _)
    have hΩ_pos : 0 < volume Ω := hΩ_open.measure_pos volume hΩ_ne
    have hΩ_fin : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
    have hΩR_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin.ne
    -- Hölder on Ω: (∫ |u|^q)^(1/q) ≤ |Ω|^(1/q - 1/N) * (∫ |u|^N)^(1/N)
    have hconj : ((N : ℝ) / q).HolderConjugate ((N : ℝ) / ((N : ℝ) - q)) := by
      rw [Real.holderConjugate_iff]
      have hNq : 0 < (N : ℝ) - q := by linarith
      refine ⟨(one_lt_div hq_pos).mpr hqN, ?_⟩
      field_simp [hN_pos.ne', hq_pos.ne', hNq.ne']; ring
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) hconj
      (f := fun x => ENNReal.ofReal (|u x| ^ q)) (g := fun _ => 1)
      ((hu_smooth.continuous.abs.rpow_const fun _ => Or.inr hq_pos.le).measurable.ennreal_ofReal).aemeasurable
      aemeasurable_const
    have hsimp_u : (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ q) ^ ((N : ℝ) / q)) =
        ∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ (N : ℝ)) := by
      congr 1; ext x
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq_pos.ne']
    have hsimp_1 : (∫⁻ _ in Ω, (1 : ℝ≥0∞) ^ ((N : ℝ) / ((N : ℝ) - q))) = volume Ω := by
      simp [ENNReal.one_rpow]
    have hhold_q : (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ q)) ^ (1 / q) ≤
        (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ (N : ℝ))) ^ (1 / (N : ℝ)) *
          (volume Ω) ^ (1 / q - 1 / (N : ℝ)) := by
      have h1 : (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ q)) ≤
          (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ (N : ℝ))) ^ (q / (N : ℝ)) *
            (volume Ω) ^ (((N : ℝ) - q) / (N : ℝ)) := by
        have h1a : 1 / ((N : ℝ) / q) = q / (N : ℝ) := one_div_div (N : ℝ) q
        have h1b : 1 / ((N : ℝ) / ((N : ℝ) - q)) = ((N : ℝ) - q) / (N : ℝ) :=
          one_div_div (N : ℝ) ((N : ℝ) - q)
        simpa only [Pi.mul_apply, mul_one, hsimp_u, hsimp_1, h1a, h1b] using hhold
      have h2 := ENNReal.rpow_le_rpow h1 (show 0 ≤ 1 / q by positivity)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
      have he1 : q / (N : ℝ) * (1 / q) = 1 / (N : ℝ) := by field_simp [hq_pos.ne', hN_pos.ne']
      have he2 : ((N : ℝ) - q) / (N : ℝ) * (1 / q) = 1 / q - 1 / (N : ℝ) := by
        field_simp [hq_pos.ne', hN_pos.ne']
      rwa [he1, he2] at h2
    -- Convert hhold_q to ℝ
    have huq_int : IntegrableOn (fun x : Space N => |u x| ^ q) Ω volume := by
      have hc : Continuous (fun x : Space N => |u x| ^ q) :=
        (hu_smooth.continuous.abs).rpow_const fun _ => Or.inr hq_pos.le
      exact (hc.integrable_of_hasCompactSupport
        (hu_supp.abs.comp_left (g := fun y : ℝ => y ^ q) (Real.zero_rpow hq_pos.ne'))).integrableOn
    have huN_int : IntegrableOn (fun x : Space N => |u x| ^ (N : ℝ)) Ω volume := by
      have hc : Continuous (fun x : Space N => |u x| ^ (N : ℝ)) :=
        (hu_smooth.continuous.abs).rpow_const fun _ => Or.inr hN_pos.le
      exact (hc.integrable_of_hasCompactSupport
        (hu_supp.abs.comp_left (g := fun y : ℝ => y ^ (N : ℝ)) (Real.zero_rpow hN_pos.ne'))).integrableOn
    have hhold_real : (∫ x in Ω, |u x| ^ q) ^ (1 / q) ≤
        (volume Ω).toReal ^ (1 / q - 1 / (N : ℝ)) * (∫ x in Ω, |u x| ^ (N : ℝ)) ^ (1 / (N : ℝ)) := by
      have hl : (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ q)) ^ (1 / q) =
          ENNReal.ofReal ((∫ x in Ω, |u x| ^ q) ^ (1 / q)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal huq_int
              (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _),
            ENNReal.ofReal_rpow_of_nonneg
              (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
      have hr : (∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ (N : ℝ))) ^ (1 / (N : ℝ)) =
          ENNReal.ofReal ((∫ x in Ω, |u x| ^ (N : ℝ)) ^ (1 / (N : ℝ))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal huN_int
              (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _),
            ENNReal.ofReal_rpow_of_nonneg
              (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
      have hvol_pow : (volume Ω) ^ (1 / q - 1 / (N : ℝ)) =
          ENNReal.ofReal ((volume Ω).toReal ^ (1 / q - 1 / (N : ℝ))) := by
        have hpos : 0 ≤ 1 / q - 1 / (N : ℝ) := by
          have : 1 / (N : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hq_pos hqN.le
          linarith
        conv_lhs => rw [← ENNReal.ofReal_toReal hΩ_fin.ne]
        rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hpos]
      rw [hl, hr, hvol_pow, mul_comm, ← ENNReal.ofReal_mul (by positivity)] at hhold_q
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hhold_q
    have hN_case := case_ge_two_ge_N hN hΩ_open hΩ_bdd le_rfl hu_smooth hu_supp hsupp
    have hq_pow_ge1 : 1 ≤ q ^ (1 - 1 / (N : ℝ)) :=
      Real.one_le_rpow hq.le (by
        have : 1 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hN_gt1.le; linarith)
    have hΩ_comb : (volume Ω).toReal ^ (1 / q - 1 / (N : ℝ)) * (volume Ω).toReal ^ (1 / (N : ℝ)) =
        (volume Ω).toReal ^ (1 / q) := by
      rw [← Real.rpow_add hΩR_pos, sub_add_cancel]
    calc (∫ x in Ω, |u x| ^ q) ^ (1 / q)
        ≤ (volume Ω).toReal ^ (1 / q - 1 / (N : ℝ)) *
            (C₀ * (volume Ω).toReal ^ (1 / (N : ℝ)) * (N : ℝ) ^ (1 - 1 / (N : ℝ)) *
              (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ))) :=
          hhold_real.trans (mul_le_mul_of_nonneg_left hN_case (Real.rpow_nonneg hΩR_pos.le _))
      _ = C * ((volume Ω).toReal ^ (1 / q - 1 / (N : ℝ)) * (volume Ω).toReal ^ (1 / (N : ℝ))) *
            1 * (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ)) := by
          dsimp [C]; ring
      _ = C * (volume Ω).toReal ^ (1 / q) * 1 *
            (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ)) := by rw [hΩ_comb]
      _ ≤ C * (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) *
            (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ)) := by
          have hfd0 : 0 ≤ (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ)) :=
            Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
          gcongr

private lemma main_proof : type_of% @OMA.S_mo_303566.main := by
  intro N hN
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨1, zero_lt_one, fun Ω hΩ_open hΩ_bdd q hq u hu_smooth hu_supp hsupp => ?_⟩
    simpa only [Nat.cast_one] using case_one Ω hΩ_open hΩ_bdd q hq u hu_smooth hu_supp hsupp
  · have hN2 : 2 ≤ N := by omega
    exact case_ge_two hN2

end MO303566Proof

theorem OMA.solution : type_of% @OMA.S_mo_303566.main :=
  MO303566Proof.main_proof
