import OMAStatements.S_mo_327576

/-!
# Disproof of MathOverflow 327576

We show that Santambrogio's bounded-domain `L²` first-variation representation for the squared
quadratic Wasserstein functional `ρ ↦ W₂²(μ, ρ)` does not extend to the unbounded domain `Ω = ℝ^d`
without additional tail hypotheses, even when all densities are continuous, bounded, and strictly
positive everywhere on `ℝ^d` (and hence lie in `𝒫_{ac,2}(ℝ^d) ∩ L²(ℝ^d) ∩ L^∞(ℝ^d)` with full
support `ℝ^d`).

In dimension `d = 1`, take the symmetric Pareto measure `μ` with density
`fPar(x) = (3 / 2) / (1 + |x|)⁴` and the symmetric Laplace measure `ρ` with density
`fLap(x) = (1 / 2) exp(-|x|)`. Both `μ` and `ρ` belong to `𝒫_{ac,2}(ℝ)` and have bounded `L²`
Lebesgue densities. Choosing the admissible perturbation `σ = μ`, we establish via one-dimensional
monotone quantile couplings (upper bound on `W₂²(μ, (1 - ε) ρ + ε μ)`) and convex Kantorovich
duality (sharp lower bound on `W₂²(μ, ρ)`) that for all `0 < ε ≤ exp(-2000)`,
`(W₂²(μ, (1 - ε) ρ + ε μ) - W₂²(μ, ρ)) / ε ≤ C₀ - (1 / 8) ε^(-1 / 4)`,
which diverges to `-∞` as `ε → 0⁺` and thus cannot converge to any finite value `∫ φ dσ - ∫ φ dρ`.
-/

namespace DisproofMo327576

open MeasureTheory Set Filter OMA.S_mo_327576
open scoped ENNReal Topology

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def e1Equiv : E1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma e1Equiv_apply (p : E1) : e1Equiv p = p 0 := rfl

private lemma e1Equiv_symm_apply (x : ℝ) : (e1Equiv.symm x) 0 = x := rfl

private lemma measurePreserving_e1Equiv : MeasurePreserving e1Equiv volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 1))

private lemma measurePreserving_e1Equiv_symm : MeasurePreserving e1Equiv.symm volume volume :=
  measurePreserving_e1Equiv.symm e1Equiv

private lemma norm_sq_e1 (p : E1) : ‖p‖ ^ 2 = (p 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs]

private lemma dist_sq_e1 (p q : E1) : dist p q ^ 2 = (p 0 - q 0) ^ 2 := by
  rw [dist_eq_norm, norm_sq_e1]; rfl

private noncomputable def measOf (f : ℝ → ℝ) : Measure E1 :=
  volume.withDensity (fun p : E1 => ENNReal.ofReal (f (p 0)))

private lemma measOf_eq_map {f : ℝ → ℝ} (hf : Measurable f) :
    measOf f = (volume.withDensity (fun x : ℝ => ENNReal.ofReal (f x))).map e1Equiv.symm := by
  ext s hs
  rw [Measure.map_apply e1Equiv.symm.measurable hs, measOf,
    withDensity_apply _ hs, withDensity_apply _ (e1Equiv.symm.measurable hs)]
  have h1 := setLIntegral_map hs (hf.ennreal_ofReal.comp e1Equiv.measurable)
    e1Equiv.symm.measurable (μ := volume)
  rw [measurePreserving_e1Equiv_symm.map_eq] at h1
  exact h1.trans (setLIntegral_congr_fun (e1Equiv.symm.measurable hs) fun _ _ => rfl)

private lemma inPac2_and_l2 {f : ℝ → ℝ} {M : ℝ}
    (hcont : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ M)
    (hint1 : ∫ x, f x = 1) (hint : Integrable f volume)
    (hmom : Integrable (fun x : ℝ => x ^ 2 * f x) volume) :
    InPac2 (measOf f) ∧ HasL2Density (measOf f) := by
  have hmeas_p : Measurable (fun p : E1 => f (p 0)) := hcont.measurable.comp e1Equiv.measurable
  have htotal : measOf f univ = 1 := by
    rw [measOf_eq_map hcont.measurable, Measure.map_apply e1Equiv.symm.measurable MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn), hint1,
      ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure (measOf f) := ⟨htotal⟩
  have hac : measOf f ≪ volume := withDensity_absolutelyContinuous _ _
  have hmom_lt : (∫⁻ p : E1, ENNReal.ofReal (‖p‖ ^ 2) ∂measOf f) < ⊤ := by
    rw [measOf_eq_map hcont.measurable,
      lintegral_map (by fun_prop) e1Equiv.symm.measurable,
      lintegral_withDensity_eq_lintegral_mul _ hcont.measurable.ennreal_ofReal (by fun_prop)]
    have heq : ∀ x : ℝ, ENNReal.ofReal (f x) * ENNReal.ofReal (‖e1Equiv.symm x‖ ^ 2) =
        ENNReal.ofReal (x ^ 2 * f x) := fun x => by
      rw [norm_sq_e1, e1Equiv_symm_apply, ← ENNReal.ofReal_mul (hnn x), mul_comm]
    simp_rw [Pi.mul_apply, heq]
    rw [← ofReal_integral_eq_lintegral_ofReal hmom
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg x) (hnn x))]
    exact ENNReal.ofReal_lt_top
  have hsq : Integrable (fun x : ℝ => f x ^ 2) volume := by
    refine (hint.const_mul M).mono' (hcont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hle x) (hnn x)
  have hl2_R : MemLp f 2 volume := (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hsq
  have hl2_E : MemLp (fun p : E1 => f (p 0)) 2 volume :=
    hl2_R.comp_measurePreserving measurePreserving_e1Equiv
  exact ⟨⟨hprob, hac, hmom_lt⟩, ⟨fun p => f (p 0), fun p => hnn (p 0), hl2_E, rfl⟩⟩

/-- Symmetric Laplace density `fLap x = (1/2) exp (-|x|)` and CDF `cdfLap`. -/
private noncomputable def fLap (x : ℝ) : ℝ := (1 / 2) * Real.exp (-|x|)

private noncomputable def cdfLap (x : ℝ) : ℝ :=
  if x < 0 then (1 / 2) * Real.exp x else 1 - (1 / 2) * Real.exp (-x)

private lemma continuous_fLap : Continuous fLap := by unfold fLap; fun_prop
private lemma fLap_nonneg (x : ℝ) : 0 ≤ fLap x := by unfold fLap; positivity
private lemma fLap_le (x : ℝ) : fLap x ≤ 1 / 2 := by
  unfold fLap
  have : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
  linarith

private lemma continuous_cdfLap : Continuous cdfLap := by
  have heq : cdfLap = fun x : ℝ =>
      if x ≤ 0 then (1 / 2 : ℝ) * Real.exp x else 1 - (1 / 2) * Real.exp (-x) := by
    ext x; unfold cdfLap
    by_cases hx : x = 0
    · subst hx; norm_num
    · by_cases hlt : x < 0
      · rw [if_pos hlt, if_pos hlt.le]
      · rw [if_neg hlt, if_neg (fun hle => hx (le_antisymm hle (le_of_not_gt hlt)))]
  rw [heq]
  have hc1 : Continuous (fun x : ℝ => (1 / 2 : ℝ) * Real.exp x) := by fun_prop
  have hc2 : Continuous (fun x : ℝ => 1 - (1 / 2 : ℝ) * Real.exp (-x)) := by fun_prop
  exact continuous_if_le continuous_id continuous_const hc1.continuousOn hc2.continuousOn
    (fun x hx => by subst hx; norm_num)

private lemma hasDerivAt_cdfLap_of_ne {x : ℝ} (hx : x ≠ 0) : HasDerivAt cdfLap (fLap x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.exp t) ((1 / 2) * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * Real.exp x = fLap x := by
      simp [fLap, abs_of_neg hlt]
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with t ht
    simp [cdfLap, ht]
  · have h1 : HasDerivAt (fun t : ℝ => 1 - (1 / 2 : ℝ) * Real.exp (-t))
        ((1 / 2) * Real.exp (-x)) x := by
      have hd : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-t))
          ((1 / 2 : ℝ) * (Real.exp (-x) * (-1))) x :=
        (((hasDerivAt_id x).neg).exp).const_mul (1 / 2 : ℝ)
      have hs : HasDerivAt (fun t : ℝ => 1 - (1 / 2 : ℝ) * Real.exp (-t))
          (0 - (1 / 2 : ℝ) * (Real.exp (-x) * (-1))) x := (hasDerivAt_const x (1 : ℝ)).sub hd
      have hv : 0 - (1 / 2 : ℝ) * (Real.exp (-x) * (-1)) = (1 / 2 : ℝ) * Real.exp (-x) := by ring
      rwa [hv] at hs
    have hval : (1 / 2 : ℝ) * Real.exp (-x) = fLap x := by
      simp [fLap, abs_of_pos hgt]
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with t ht
    simp [cdfLap, not_lt.mpr ht.le]

private lemma tendsto_cdfLap_atBot : Tendsto cdfLap atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.exp x) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (1 / 2 : ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  simp [cdfLap, hx]

private lemma tendsto_cdfLap_atTop : Tendsto cdfLap atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 - (1 / 2 : ℝ) * Real.exp (-x)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1 / 2 : ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp [cdfLap, not_lt.mpr hx]

private lemma cdf_integral_of_piecewise {f F : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hF_cont : Continuous F) (hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt F (f x) x)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) :
    Integrable f volume ∧ (∫ x, f x = 1) ∧ ∀ a : ℝ, ∫ x in Iic a, f x = F a := by
  have hftc : ∀ a b : ℝ, a ≤ b → ∫ x in a..b, f x = F b - F a := by
    intro a b hab
    have hno_zero : ∀ u v : ℝ, u ≤ v → (∀ x ∈ Ioo u v, x ≠ 0) → ∫ x in u..v, f x = F v - F u :=
      fun u v huv hne =>
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hF_cont.continuousOn
          (fun x hx => hderiv x (hne x hx)) (hf_cont.intervalIntegrable u v)
    by_cases hb0 : b ≤ 0
    · exact hno_zero a b hab fun x hx => (lt_of_lt_of_le hx.2 hb0).ne
    · by_cases ha0 : 0 ≤ a
      · exact hno_zero a b hab fun x hx => (lt_of_le_of_lt ha0 hx.1).ne'
      · push Not at hb0 ha0
        have h1 := hno_zero a 0 ha0.le fun x hx => hx.2.ne
        have h2 := hno_zero 0 b hb0.le fun x hx => hx.1.ne'
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable a 0) (hf_cont.intervalIntegrable 0 b), h1, h2]
        ring
  have hIoi0 : IntegrableOn f (Ioi 0) volume ∧ ∫ x in Ioi (0 : ℝ), f x = 1 - F 0 := by
    have ht : Tendsto (fun b : ℝ => F b - F 0) atTop (𝓝 (1 - F 0)) := htop.sub_const _
    have hint_on : IntegrableOn f (Ioi 0) volume :=
      integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 - F 0) 0
        (fun b => (hf_cont.integrableOn_Ioc)) tendsto_id
        (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
          have heq : ∫ x in (0 : ℝ)..id b, ‖f x‖ = F b - F 0 := by
            dsimp [id]; rw [← hftc 0 b hb]
            exact intervalIntegral.integral_congr fun x _ => by
              exact abs_of_nonneg (hf_nn x)
          rw [heq]
          exact ge_of_tendsto ht (by
            filter_upwards [eventually_ge_atTop b] with c hc
            have : 0 ≤ ∫ x in b..c, f x :=
              intervalIntegral.integral_nonneg hc fun x _ => hf_nn x
            linarith [hftc b c hc]))
    have hval : Tendsto (fun b : ℝ => ∫ x in (0 : ℝ)..b, f x) atTop (𝓝 (∫ x in Ioi (0 : ℝ), f x)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hint_on tendsto_id
    have hval2 : Tendsto (fun b : ℝ => ∫ x in (0 : ℝ)..b, f x) atTop (𝓝 (1 - F 0)) :=
      ht.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb; exact (hftc 0 b hb).symm)
    exact ⟨hint_on, tendsto_nhds_unique hval hval2⟩
  have hIic : ∀ a : ℝ, IntegrableOn f (Iic a) volume ∧ ∫ x in Iic a, f x = F a := by
    intro a
    have ht : Tendsto (fun b : ℝ => F a - F (-b)) atTop (𝓝 (F a)) := by
      simpa using (tendsto_const_nhds (x := F a)).sub (hbot.comp tendsto_neg_atTop_atBot)
    have hgn : Continuous (fun x : ℝ => f (-x)) := hf_cont.comp continuous_neg
    have hftc_neg : ∀ u v : ℝ, u ≤ v → ∫ x in u..v, f (-x) = F (-u) - F (-v) := fun u v huv => by
      rw [intervalIntegral.integral_comp_neg, hftc (-v) (-u) (by linarith)]
    have hIoi_neg : IntegrableOn (fun x : ℝ => f (-x)) (Ioi (-a)) volume :=
      integrableOn_Ioi_of_intervalIntegral_norm_bounded (F a) (-a)
        (fun _ => hgn.integrableOn_Ioc) tendsto_id
        (by
          filter_upwards [eventually_ge_atTop (-a)] with b hb
          have heq : ∫ x in (-a)..id b, ‖f (-x)‖ = F a - F (-b) := by
            dsimp [id]
            have hf0 : F a - F (-b) = F (-(-a)) - F (-b) := by rw [neg_neg]
            rw [hf0, ← hftc_neg (-a) b hb]
            exact intervalIntegral.integral_congr fun x _ => by
              exact abs_of_nonneg (hf_nn (-x))
          rw [heq]
          exact ge_of_tendsto ht (by
            filter_upwards [eventually_ge_atTop b] with c hc
            have : 0 ≤ ∫ x in b..c, f (-x) :=
              intervalIntegral.integral_nonneg hc fun x _ => hf_nn (-x)
            linarith [hftc_neg b c hc]))
    have hval := intervalIntegral_tendsto_integral_Ioi (-a) hIoi_neg tendsto_id
    have hval2 : Tendsto (fun b : ℝ => ∫ x in (-a)..b, f (-x)) atTop (𝓝 (F a)) :=
      ht.congr' (by filter_upwards [eventually_ge_atTop (-a)] with b hb; rw [hftc_neg (-a) b hb, neg_neg])
    have heq_neg : ∫ x in Ioi (-a), f (-x) = F a := tendsto_nhds_unique hval hval2
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume := Measure.measurePreserving_neg volume
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio a = Ioi (-a) := by ext x; simp
    have hIio : IntegrableOn f (Iio a) volume := by
      have hiff := hmp.integrableOn_comp_preimage (f := f) (s := Iio a) (Homeomorph.neg ℝ).measurableEmbedding
      rw [hpre] at hiff
      exact hiff.mp hIoi_neg
    have hint_on : IntegrableOn f (Iic a) volume := hIio.congr_set_ae Iio_ae_eq_Iic.symm
    have hint_eq : ∫ x in Iic a, f x = ∫ x in Ioi (-a), f (-x) := by
      rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← hpre]
      exact (hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding f (Iio a)).symm
    exact ⟨hint_on, hint_eq.trans heq_neg⟩
  have hint_all : Integrable f volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hIic 0).1.union hIoi0.1
  have htot : ∫ x, f x = 1 := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi (hIic 0).1 hIoi0.1,
      (hIic 0).2, hIoi0.2]
    ring
  exact ⟨hint_all, htot, fun a => (hIic a).2⟩

private lemma fLap_props :
    Integrable fLap volume ∧ (∫ x, fLap x = 1) ∧ ∀ a : ℝ, ∫ x in Iic a, fLap x = cdfLap a :=
  cdf_integral_of_piecewise continuous_fLap fLap_nonneg continuous_cdfLap
    (fun _ hx => hasDerivAt_cdfLap_of_ne hx) tendsto_cdfLap_atBot tendsto_cdfLap_atTop

/-- Symmetric Pareto density `fPar x = (3/2) / (1 + |x|)^4` and CDF `cdfPar`. -/
private noncomputable def fPar (x : ℝ) : ℝ := (3 / 2) / (1 + |x|) ^ 4

private noncomputable def cdfPar (x : ℝ) : ℝ :=
  if x < 0 then (1 / 2) / (1 - x) ^ 3 else 1 - (1 / 2) / (1 + x) ^ 3

private lemma continuous_fPar : Continuous fPar := by
  unfold fPar
  exact continuous_const.div (by fun_prop) (fun x => by positivity)

private lemma fPar_nonneg (x : ℝ) : 0 ≤ fPar x := by unfold fPar; positivity

private lemma fPar_le (x : ℝ) : fPar x ≤ 3 / 2 := by
  unfold fPar
  have h1 : (1 : ℝ) ≤ (1 + |x|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg x])
  exact div_le_self (by norm_num) h1

private lemma continuous_cdfPar : Continuous cdfPar := by
  have heq : cdfPar = fun x : ℝ =>
      if x ≤ 0 then (1 / 2 : ℝ) / (1 - x) ^ 3 else 1 - (1 / 2) / (1 + x) ^ 3 := by
    ext x; unfold cdfPar
    by_cases hx : x = 0
    · subst hx; norm_num
    · by_cases hlt : x < 0
      · rw [if_pos hlt, if_pos hlt.le]
      · rw [if_neg hlt, if_neg (fun hle => hx (le_antisymm hle (le_of_not_gt hlt)))]
  rw [heq]
  refine continuous_if_le continuous_id continuous_const ?_ ?_ (fun x hx => by subst hx; norm_num)
  · exact continuousOn_const.div (Continuous.continuousOn (by fun_prop))
      (fun x (hx : x ≤ 0) => pow_ne_zero 3 (by linarith))
  · exact continuousOn_const.sub (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
      (fun x (hx : 0 ≤ x) => pow_ne_zero 3 (by linarith)))

private lemma hasDerivAt_cdfPar_of_ne {x : ℝ} (hx : x ≠ 0) : HasDerivAt cdfPar (fPar x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hpos : 0 < 1 - x := by linarith
    have hpow : HasDerivAt (fun t : ℝ => (1 - t) ^ 3) (3 * (1 - x) ^ 2 * (0 - 1)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 3
    have hdiv := (hpow.inv (by positivity)).const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (-(3 * (1 - x) ^ 2 * (0 - 1)) / ((1 - x) ^ 3) ^ 2) = fPar x := by
      unfold fPar; rw [abs_of_neg hlt, show 1 + -x = 1 - x by ring]
      field_simp [hpos.ne']; ring
    rw [hval] at hdiv
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with t ht
    simp [cdfPar, ht, div_eq_mul_inv]
  · have hpos : 0 < 1 + x := by linarith
    have hpow : HasDerivAt (fun t : ℝ => (1 + t) ^ 3) (3 * (1 + x) ^ 2 * (0 + 1)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).pow 3
    have hdiv : HasDerivAt (fun t : ℝ => 1 - (1 / 2 : ℝ) * ((1 + t) ^ 3)⁻¹)
        (0 - (1 / 2 : ℝ) * (-(3 * (1 + x) ^ 2 * (0 + 1)) / ((1 + x) ^ 3) ^ 2)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hpow.inv (by positivity)).const_mul (1 / 2 : ℝ))
    have hval : 0 - (1 / 2 : ℝ) * (-(3 * (1 + x) ^ 2 * (0 + 1)) / ((1 + x) ^ 3) ^ 2) = fPar x := by
      unfold fPar; rw [abs_of_pos hgt]; field_simp [hpos.ne']; ring
    rw [hval] at hdiv
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with t ht
    simp [cdfPar, not_lt.mpr ht.le, div_eq_mul_inv]

private lemma tendsto_cdfPar_atBot : Tendsto cdfPar atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 - x) ^ 3) atBot atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
      (tendsto_atTop_add_const_left atBot 1 tendsto_neg_atBot_atTop)
  have h : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * ((1 - x) ^ 3)⁻¹) atBot (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (1 / 2 : ℝ)
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  simp [cdfPar, hx, div_eq_mul_inv]

private lemma tendsto_cdfPar_atTop : Tendsto cdfPar atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => (1 + x) ^ 3) atTop atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have h : Tendsto (fun x : ℝ => 1 - (1 / 2 : ℝ) * ((1 + x) ^ 3)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp h1).const_mul (1 / 2 : ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp [cdfPar, not_lt.mpr hx, div_eq_mul_inv]

private lemma fPar_props :
    Integrable fPar volume ∧ (∫ x, fPar x = 1) ∧ ∀ a : ℝ, ∫ x in Iic a, fPar x = cdfPar a :=
  cdf_integral_of_piecewise continuous_fPar fPar_nonneg continuous_cdfPar
    (fun _ hx => hasDerivAt_cdfPar_of_ne hx) tendsto_cdfPar_atBot tendsto_cdfPar_atTop

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun x : ℝ => 1 / (1 + |x|) ^ 2) volume := by
  let F : ℝ → ℝ := fun x => if x < 0 then (1 / 2 : ℝ) / (1 - x) else 1 - (1 / 2) / (1 + x)
  have hf_cont : Continuous (fun x : ℝ => (1 / 2 : ℝ) / (1 + |x|) ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  have hF_cont : Continuous F := by
    have heq : F = fun x : ℝ => if x ≤ 0 then (1 / 2 : ℝ) / (1 - x) else 1 - (1 / 2) / (1 + x) := by
      ext x; dsimp [F]
      by_cases hx : x = 0
      · subst hx; norm_num
      · by_cases hlt : x < 0
        · rw [if_pos hlt, if_pos hlt.le]
        · rw [if_neg hlt, if_neg (fun hle => hx (le_antisymm hle (le_of_not_gt hlt)))]
    rw [heq]
    refine continuous_if_le continuous_id continuous_const ?_ ?_ (fun x hx => by subst hx; norm_num)
    · exact continuousOn_const.div (Continuous.continuousOn (by fun_prop))
        (fun x (hx : x ≤ 0) => by linarith)
    · exact continuousOn_const.sub (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
        (fun x (hx : 0 ≤ x) => by linarith))
  have hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt F ((1 / 2 : ℝ) / (1 + |x|) ^ 2) x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hp : 0 < 1 - x := by linarith
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        have hs : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
          (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        rwa [show (0 : ℝ) - 1 = -1 by ring] at hs
      have hd : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (1 - t)⁻¹)
          ((1 / 2 : ℝ) * (-(-1) / (1 - x) ^ 2)) x := (hsub.inv hp.ne').const_mul (1 / 2 : ℝ)
      have hv : (1 / 2 : ℝ) * (-(-1) / (1 - x) ^ 2) = (1 / 2) / (1 + |x|) ^ 2 := by
        rw [abs_of_neg hlt]; ring
      rw [hv] at hd
      exact hd.congr_of_eventuallyEq (by filter_upwards [gt_mem_nhds hlt] with t ht; simp [F, ht, div_eq_mul_inv])
    · have hp : 0 < 1 + x := by linarith
      have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        have hs : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) x :=
          (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
        rwa [zero_add] at hs
      have hd : HasDerivAt (fun t : ℝ => 1 - (1 / 2 : ℝ) * (1 + t)⁻¹)
          (0 - (1 / 2 : ℝ) * (-1 / (1 + x) ^ 2)) x :=
        (hasDerivAt_const x (1 : ℝ)).sub ((hadd.inv hp.ne').const_mul (1 / 2 : ℝ))
      have hv : 0 - (1 / 2 : ℝ) * (-1 / (1 + x) ^ 2) = (1 / 2) / (1 + |x|) ^ 2 := by
        rw [abs_of_pos hgt]; ring
      rw [hv] at hd
      exact hd.congr_of_eventuallyEq
        (by filter_upwards [lt_mem_nhds hgt] with t ht; simp [F, not_lt.mpr ht.le, div_eq_mul_inv])
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * (1 + -x)⁻¹) atBot (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atBot 1 tendsto_neg_atBot_atTop)).const_mul (1 / 2 : ℝ)
    have h : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * (1 - x)⁻¹) atBot (𝓝 0) := by
      simpa [sub_eq_add_neg] using h
    exact h.congr' (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx; simp [F, hx, div_eq_mul_inv])
  have htop : Tendsto F atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 - (1 / 2 : ℝ) * (1 + x)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul (1 / 2 : ℝ))
    exact h.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simp [F, not_lt.mpr hx, div_eq_mul_inv])
  have hhalf := (cdf_integral_of_piecewise hf_cont (fun x => by positivity) hF_cont hderiv hbot htop).1
  refine (hhalf.const_mul 2).congr (Eventually.of_forall fun x => by dsimp; ring)

private lemma exp_ge_quartic {t : ℝ} (ht : 0 ≤ t) : 1 + t ^ 4 / 24 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [sq_nonneg t, mul_nonneg ht (sq_nonneg t)]

private lemma integrable_mom_fLap : Integrable (fun x : ℝ => x ^ 2 * fLap x) volume := by
  refine (integrable_inv_one_add_abs_sq.const_mul 24).mono'
    ((continuous_id.pow 2).mul continuous_fLap).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (fLap_nonneg x))]
  unfold fLap
  rw [Real.exp_neg]
  have h1 := exp_ge_quartic (abs_nonneg x)
  have hpos1 : 0 < Real.exp |x| := Real.exp_pos _
  have hpos2 : 0 < (1 + |x|) ^ 2 := by positivity
  have hle : x ^ 2 * (1 + |x|) ^ 2 ≤ 48 * (1 + |x| ^ 4 / 24) := by
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hx2]
    nlinarith [sq_nonneg (|x| ^ 2 - 1), sq_nonneg (|x| - 1), abs_nonneg x]
  have hle2 : x ^ 2 * (1 + |x|) ^ 2 ≤ 48 * Real.exp |x| := by linarith
  calc x ^ 2 * (1 / 2 * (Real.exp |x|)⁻¹)
      = x ^ 2 / (2 * Real.exp |x|) := by ring
    _ ≤ 24 * (1 / (1 + |x|) ^ 2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos2]; linarith

private lemma integrable_mom_fPar : Integrable (fun x : ℝ => x ^ 2 * fPar x) volume := by
  refine (integrable_inv_one_add_abs_sq.const_mul (3 / 2)).mono'
    ((continuous_id.pow 2).mul continuous_fPar).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (fPar_nonneg x))]
  unfold fPar
  have hx2 : x ^ 2 ≤ (1 + |x|) ^ 2 := by
    rw [← sq_abs x]; nlinarith [abs_nonneg x]
  have hp : 0 < (1 + |x|) ^ 2 := by positivity
  calc x ^ 2 * (3 / 2 / (1 + |x|) ^ 4)
      = (3 / 2) * (x ^ 2 / ((1 + |x|) ^ 2 * (1 + |x|) ^ 2)) := by ring
    _ ≤ (3 / 2) * ((1 + |x|) ^ 2 / ((1 + |x|) ^ 2 * (1 + |x|) ^ 2)) := by gcongr
    _ = (3 / 2) * (1 / (1 + |x|) ^ 2) := by field_simp [hp.ne']

private noncomputable def muMeas : Measure E1 := measOf fPar
private noncomputable def rhoMeas : Measure E1 := measOf fLap

private lemma mu_pac2_l2 : InPac2 muMeas ∧ HasL2Density muMeas :=
  inPac2_and_l2 continuous_fPar fPar_nonneg fPar_le
    fPar_props.2.1 fPar_props.1 integrable_mom_fPar

private lemma rho_pac2_l2 : InPac2 rhoMeas ∧ HasL2Density rhoMeas :=
  inPac2_and_l2 continuous_fLap fLap_nonneg fLap_le
    fLap_props.2.1 fLap_props.1 integrable_mom_fLap

private lemma cdfLap_mem_Ioo (x : ℝ) : cdfLap x ∈ Ioo (0 : ℝ) 1 := by
  unfold cdfLap
  split_ifs with h
  · exact ⟨by positivity, by linarith [Real.exp_lt_one_iff.mpr h]⟩
  · have hnn : 0 ≤ x := le_of_not_gt h
    exact ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)],
      by linarith [Real.exp_pos (-x)]⟩

private lemma cdfPar_mem_Ioo (x : ℝ) : cdfPar x ∈ Ioo (0 : ℝ) 1 := by
  unfold cdfPar
  split_ifs with h
  · have h1 : (1 : ℝ) < (1 - x) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    exact ⟨by positivity, by linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h1.le]⟩
  · have h1 : (1 : ℝ) ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith)
    have h1' : (1 : ℝ) ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith [le_of_not_gt h])
    exact ⟨by linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h1'],
      by have hnn : 0 ≤ x := le_of_not_gt h; have hp : 0 < (1 / 2 : ℝ) / (1 + x) ^ 3 := div_pos (by norm_num) (pow_pos (by linarith) 3); linarith⟩

private lemma strictMono_cdfLap : StrictMono cdfLap := by
  intro a b hab
  have h1 := fLap_props.2.2 a
  have h2 := fLap_props.2.2 b
  have hpos : 0 < ∫ x in a..b, fLap x :=
    intervalIntegral.integral_pos hab continuous_fLap.continuousOn
      (fun x _ => fLap_nonneg x) ⟨a, left_mem_Icc.mpr hab.le, by unfold fLap; positivity⟩
  have hdiff : cdfLap b - cdfLap a = ∫ x in a..b, fLap x := by
    rw [← h2, ← h1, intervalIntegral.integral_of_le hab.le]
    have hsub : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab.le).symm
    rw [hsub, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (fLap_props.1.integrableOn) (fLap_props.1.integrableOn)]
    ring
  linarith

private lemma strictMono_cdfPar : StrictMono cdfPar := by
  intro a b hab
  have hpos : 0 < ∫ x in a..b, fPar x :=
    intervalIntegral.integral_pos hab continuous_fPar.continuousOn
      (fun x _ => fPar_nonneg x) ⟨a, left_mem_Icc.mpr hab.le, by unfold fPar; positivity⟩
  have hdiff : cdfPar b - cdfPar a = ∫ x in a..b, fPar x := by
    rw [← fPar_props.2.2 b, ← fPar_props.2.2 a, intervalIntegral.integral_of_le hab.le]
    have hsub : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab.le).symm
    rw [hsub, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      fPar_props.1.integrableOn fPar_props.1.integrableOn]
    ring
  linarith

private noncomputable def lam0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private lemma map_quantile_eq {f F Q : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hF_eq : ∀ a : ℝ, ∫ x in Iic a, f x = F a)
    (hF_mem : ∀ a : ℝ, F a ∈ Ioo (0 : ℝ) 1)
    (hF_mono : StrictMono F)
    (hQ_meas : Measurable Q)
    (hFQ : ∀ u ∈ Ioo (0 : ℝ) 1, F (Q u) = u) :
    (lam0.map Q).map e1Equiv.symm = measOf f := by
  rw [measOf_eq_map hf_meas]
  congr 1
  have : IsFiniteMeasure (lam0.map Q) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hQ_meas MeasurableSet.univ, preimage_univ, lam0,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.withDensity (fun x : ℝ => ENNReal.ofReal (f x))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hQ_meas measurableSet_Iic, lam0,
    Measure.restrict_apply (hQ_meas measurableSet_Iic),
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nn),
    hF_eq a]
  have hset : Q ⁻¹' Iic a ∩ Ioo (0 : ℝ) 1 = Ioc 0 (F a) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨hQa, hu0, hu1⟩
      exact ⟨hu0, by rw [← hFQ u ⟨hu0, hu1⟩]; exact hF_mono.monotone hQa⟩
    · rintro ⟨hu0, huF⟩
      have hu1 : u < 1 := lt_of_le_of_lt huF (hF_mem a).2
      refine ⟨hF_mono.le_iff_le.mp (by rw [hFQ u ⟨hu0, hu1⟩]; exact huF), hu0, hu1⟩
  rw [hset, Real.volume_Ioc, sub_zero]

/-- Tail quantile functions on `s ∈ (0, 1)`. -/
private noncomputable def qLap (s : ℝ) : ℝ := -Real.log s
private noncomputable def qPar (s : ℝ) : ℝ := s ^ (-(1 / 3 : ℝ)) - 1

private noncomputable def QLap (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then Real.log (2 * u) else -Real.log (2 * (1 - u))

private noncomputable def QPar (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then 1 - (2 * u) ^ (-(1 / 3 : ℝ)) else (2 * (1 - u)) ^ (-(1 / 3 : ℝ)) - 1

private lemma continuousOn_QLap : ContinuousOn QLap (Ioo 0 1) := by
  intro u ⟨hu0, hu1⟩
  have ha1 : ContinuousAt (fun t : ℝ => Real.log (2 * t)) u :=
    ContinuousAt.log (by fun_prop) (by linarith)
  have ha2 : ContinuousAt (fun t : ℝ => -Real.log (2 * (1 - t))) u :=
    (ContinuousAt.log (by fun_prop) (by linarith)).neg
  have h1 : ContinuousWithinAt (fun t : ℝ => Real.log (2 * t)) (Ioo 0 1 ∩ Iic (1 / 2)) u :=
    ha1.continuousWithinAt
  have h2 : ContinuousWithinAt (fun t : ℝ => -Real.log (2 * (1 - t))) (Ioo 0 1 ∩ Ici (1 / 2)) u :=
    ha2.continuousWithinAt
  rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
  · have hc : ContinuousAt QLap u := Tendsto.congr'
      (by filter_upwards [gt_mem_nhds hlt] with t ht; exact (if_pos ht.le).symm)
      (by rw [show QLap u = Real.log (2 * u) from if_pos hlt.le]; exact ha1)
    exact hc.continuousWithinAt
  · have h1' : ContinuousWithinAt QLap (Ioo 0 1 ∩ Iic (1 / 2)) (1 / 2) :=
      h1.congr (fun t ht => if_pos ht.2) (by norm_num [QLap])
    have h2' : ContinuousWithinAt QLap (Ioo 0 1 ∩ Ici (1 / 2)) (1 / 2) :=
      h2.congr (fun t ht => by
        unfold QLap; split_ifs with h
        · have : t = 1 / 2 := le_antisymm h ht.2; subst this; norm_num
        · rfl) (by norm_num [QLap])
    have hunion : Ioo (0 : ℝ) 1 = (Ioo 0 1 ∩ Iic (1 / 2)) ∪ (Ioo 0 1 ∩ Ici (1 / 2)) := by
      ext t; simp only [mem_inter_iff, mem_union, mem_Iic, mem_Ici]
      exact ⟨fun ht => (le_total t (1 / 2)).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩),
        by rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht⟩
    rw [ContinuousWithinAt, hunion, nhdsWithin_union, tendsto_sup]
    exact ⟨h1', h2'⟩
  · have hc : ContinuousAt QLap u := Tendsto.congr'
      (by filter_upwards [lt_mem_nhds hgt] with t ht; exact (if_neg (not_le.mpr ht)).symm)
      (by rw [show QLap u = -Real.log (2 * (1 - u)) from if_neg (not_le.mpr hgt)]; exact ha2)
    exact hc.continuousWithinAt

private lemma continuousOn_QPar : ContinuousOn QPar (Ioo 0 1) := by
  intro u ⟨hu0, hu1⟩
  have ha1 : ContinuousAt (fun t : ℝ => 1 - (2 * t) ^ (-(1 / 3 : ℝ))) u :=
    continuousAt_const.sub (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith)))
  have ha2 : ContinuousAt (fun t : ℝ => (2 * (1 - t)) ^ (-(1 / 3 : ℝ)) - 1) u :=
    (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith))).sub continuousAt_const
  rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
  · have hc : ContinuousAt QPar u := Tendsto.congr'
      (by filter_upwards [gt_mem_nhds hlt] with t ht; exact (if_pos ht.le).symm)
      (by rw [show QPar u = 1 - (2 * u) ^ (-(1 / 3 : ℝ)) from if_pos hlt.le]; exact ha1)
    exact hc.continuousWithinAt
  · have h1' : ContinuousWithinAt QPar (Ioo 0 1 ∩ Iic (1 / 2)) (1 / 2) :=
      ha1.continuousWithinAt.congr (fun t ht => if_pos ht.2) (by norm_num [QPar])
    have h2' : ContinuousWithinAt QPar (Ioo 0 1 ∩ Ici (1 / 2)) (1 / 2) :=
      ha2.continuousWithinAt.congr (fun t ht => by
        unfold QPar; split_ifs with h
        · have : t = 1 / 2 := le_antisymm h ht.2; subst this; norm_num
        · rfl) (by norm_num [QPar])
    have hunion : Ioo (0 : ℝ) 1 = (Ioo 0 1 ∩ Iic (1 / 2)) ∪ (Ioo 0 1 ∩ Ici (1 / 2)) := by
      ext t; simp only [mem_inter_iff, mem_union, mem_Iic, mem_Ici]
      exact ⟨fun ht => (le_total t (1 / 2)).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩),
        by rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht⟩
    rw [ContinuousWithinAt, hunion, nhdsWithin_union, tendsto_sup]
    exact ⟨h1', h2'⟩
  · have hc : ContinuousAt QPar u := Tendsto.congr'
      (by filter_upwards [lt_mem_nhds hgt] with t ht; exact (if_neg (not_le.mpr ht)).symm)
      (by rw [show QPar u = (2 * (1 - u)) ^ (-(1 / 3 : ℝ)) - 1 from if_neg (not_le.mpr hgt)]; exact ha2)
    exact hc.continuousWithinAt

private lemma measurable_QLap : Measurable QLap := by
  unfold QLap
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (by fun_prop) (by fun_prop)

private lemma measurable_QPar : Measurable QPar := by
  unfold QPar
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_const.sub ((measurable_const.mul measurable_id).pow_const _))
    (((measurable_const.mul (measurable_const.sub measurable_id)).pow_const _).sub measurable_const)

private lemma cdfLap_QLap {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : cdfLap (QLap u) = u := by
  rcases hu with ⟨hu0, hu1⟩
  unfold QLap
  split_ifs with h
  · rcases eq_or_lt_of_le h with rfl | hlt
    · norm_num [cdfLap]
    · have hneg : Real.log (2 * u) < 0 := Real.log_neg (by linarith) (by linarith)
      rw [cdfLap, if_pos hneg, Real.exp_log (by linarith)]; ring
  · push Not at h
    have hpos : 0 < -Real.log (2 * (1 - u)) :=
      neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    rw [cdfLap, if_neg (not_lt.mpr hpos.le), neg_neg, Real.exp_log (by linarith)]; ring

private lemma rpow_neg_third_cubed {s : ℝ} (hs : 0 < s) : (s ^ (-(1 / 3 : ℝ))) ^ 3 = s⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  norm_num
  exact Real.rpow_neg_one s

private lemma cdfPar_QPar {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : cdfPar (QPar u) = u := by
  rcases hu with ⟨hu0, hu1⟩
  unfold QPar
  split_ifs with h
  · have hs : 0 < 2 * u := by linarith
    rcases eq_or_lt_of_le h with rfl | hlt
    · norm_num [cdfPar]
    · have h2u1 : 2 * u < 1 := by linarith
      have hgt1 : (1 : ℝ) ^ (-(1 / 3 : ℝ)) < (2 * u) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_lt_rpow_of_neg hs h2u1 (by norm_num)
      rw [Real.one_rpow] at hgt1
      have hneg : 1 - (2 * u) ^ (-(1 / 3 : ℝ)) < 0 := by linarith
      rw [cdfPar, if_pos hneg]
      have hsub : 1 - (1 - (2 * u) ^ (-(1 / 3 : ℝ))) = (2 * u) ^ (-(1 / 3 : ℝ)) := by ring
      rw [hsub, rpow_neg_third_cubed hs, div_inv_eq_mul]; ring
  · push Not at h
    have hs : 0 < 2 * (1 - u) := by linarith
    have h2u1 : 2 * (1 - u) < 1 := by linarith
    have hgt1 : (1 : ℝ) ^ (-(1 / 3 : ℝ)) < (2 * (1 - u)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_lt_rpow_of_neg hs h2u1 (by norm_num)
    rw [Real.one_rpow] at hgt1
    have hpos : 0 < (2 * (1 - u)) ^ (-(1 / 3 : ℝ)) - 1 := by linarith
    rw [cdfPar, if_neg (not_lt.mpr hpos.le)]
    have hadd : 1 + ((2 * (1 - u)) ^ (-(1 / 3 : ℝ)) - 1) = (2 * (1 - u)) ^ (-(1 / 3 : ℝ)) := by ring
    rw [hadd, rpow_neg_third_cubed hs, div_inv_eq_mul]; ring

private lemma QLap_cdfLap (x : ℝ) : QLap (cdfLap x) = x :=
  strictMono_cdfLap.injective (cdfLap_QLap (cdfLap_mem_Ioo x))

private lemma QPar_cdfPar (x : ℝ) : QPar (cdfPar x) = x :=
  strictMono_cdfPar.injective (cdfPar_QPar (cdfPar_mem_Ioo x))

private lemma monotoneOn_QPar : MonotoneOn QPar (Ioo 0 1) := by
  intro a ha b hb hab
  rw [← strictMono_cdfPar.le_iff_le, cdfPar_QPar ha, cdfPar_QPar hb]
  exact hab

private lemma map_QLap_eq : (lam0.map QLap).map e1Equiv.symm = rhoMeas :=
  map_quantile_eq continuous_fLap.measurable fLap_nonneg fLap_props.1 fLap_props.2.2
    cdfLap_mem_Ioo strictMono_cdfLap measurable_QLap (fun _ hu => cdfLap_QLap hu)

private lemma map_QPar_eq : (lam0.map QPar).map e1Equiv.symm = muMeas :=
  map_quantile_eq continuous_fPar.measurable fPar_nonneg fPar_props.1 fPar_props.2.2
    cdfPar_mem_Ioo strictMono_cdfPar measurable_QPar (fun _ hu => cdfPar_QPar hu)

/-- Tail survival and quantile of the perturbed density `(1 - ε) fLap + ε fPar`. -/
private noncomputable def gEps (ε x : ℝ) : ℝ :=
  (1 - ε) * Real.exp (-x) + ε / (1 + x) ^ 3

private lemma strictAntiOn_gEps {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (gEps ε) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (_ : 0 ≤ b) hab
  unfold gEps
  have h1 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : 1 / (1 + b) ^ 3 < 1 / (1 + a) ^ 3 :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num))
  have h1' : (1 - ε) * Real.exp (-b) < (1 - ε) * Real.exp (-a) :=
    mul_lt_mul_of_pos_left h1 (by linarith [hε.2])
  have h2' : ε / (1 + b) ^ 3 < ε / (1 + a) ^ 3 := by
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h2 hε.1
  linarith

private lemma exists_gEps_eq {ε s : ℝ} (_hε : ε ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ x : ℝ, 0 < x ∧ gEps ε x = s := by
  have hcont : ContinuousOn (gEps ε) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).add
      (continuousOn_const.div (Continuous.continuousOn (by fun_prop))
        (fun x (hx : 0 ≤ x) => pow_ne_zero 3 (by linarith)))
  have h0 : gEps ε 0 = 1 := by unfold gEps; norm_num
  have htop : Tendsto (gEps ε) atTop (𝓝 0) := by
    unfold gEps
    have h1 : Tendsto (fun x : ℝ => (1 - ε) * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1 - ε)
    have h2 : Tendsto (fun x : ℝ => ε * ((1 + x) ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_atTop_add_const_left atTop 1 tendsto_id))).const_mul ε
    simpa [div_eq_mul_inv] using h1.add h2
  obtain ⟨B, hB0, hBs⟩ : ∃ B : ℝ, 0 ≤ B ∧ gEps ε B ≤ s := by
    have hlt := (htop.eventually (gt_mem_nhds hs.1)).and (eventually_ge_atTop (0 : ℝ))
    obtain ⟨B, hB1, hB2⟩ := hlt.exists
    exact ⟨B, hB2, hB1.le⟩
  have hmem : s ∈ Icc (gEps ε B) (gEps ε 0) := ⟨hBs, h0 ▸ hs.2.le⟩
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hB0 (hcont.mono Icc_subset_Ici_self) hmem
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (fun he => by rw [← he, h0] at hgx; exact hs.2.ne hgx.symm)
  exact ⟨x, hxpos, hgx⟩

private noncomputable def qEps (ε s : ℝ) : ℝ :=
  if h : ε ∈ Ioo (0 : ℝ) 1 ∧ s ∈ Ioo (0 : ℝ) 1 then
    Classical.choose (exists_gEps_eq h.1 h.2)
  else 0

private lemma qEps_spec {ε s : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < qEps ε s ∧ gEps ε (qEps ε s) = s := by
  unfold qEps
  rw [dif_pos ⟨hε, hs⟩]
  exact Classical.choose_spec (exists_gEps_eq hε hs)

private lemma strictAntiOn_qEps {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (qEps ε) (Ioo 0 1) := by
  intro a ha b hb hab
  obtain ⟨ha0, hga⟩ := qEps_spec hε ha
  obtain ⟨hb0, hgb⟩ := qEps_spec hε hb
  by_contra hle
  push Not at hle
  have := (strictAntiOn_gEps hε).antitoneOn (mem_Ici.mpr ha0.le) (mem_Ici.mpr hb0.le) hle
  linarith

private lemma qEps_le_max {ε s : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    qEps ε s ≤ max (qLap s) (qPar s) := by
  set M := max (qLap s) (qPar s)
  have hL : 0 < qLap s := neg_pos.mpr (Real.log_neg hs.1 hs.2)
  have hM0 : 0 ≤ M := le_trans hL.le (le_max_left _ _)
  have heL : Real.exp (-M) ≤ s := by
    have hML : qLap s ≤ M := le_max_left _ _
    calc Real.exp (-M) ≤ Real.exp (-qLap s) := Real.exp_le_exp.mpr (by linarith)
      _ = s := by unfold qLap; rw [neg_neg, Real.exp_log hs.1]
  have heP : 1 / (1 + M) ^ 3 ≤ s := by
    have hMP : qPar s ≤ M := le_max_right _ _
    have hs1 : 0 < s ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hs.1 _
    have h1 : s ^ (-(1 / 3 : ℝ)) ≤ 1 + M := by unfold qPar at hMP; linarith
    calc 1 / (1 + M) ^ 3 ≤ 1 / (s ^ (-(1 / 3 : ℝ))) ^ 3 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hs1.le h1 3)
      _ = s := by rw [rpow_neg_third_cubed hs.1, one_div, inv_inv]
  have hgM : gEps ε M ≤ s := by
    unfold gEps
    have h1 : (1 - ε) * Real.exp (-M) ≤ (1 - ε) * s :=
      mul_le_mul_of_nonneg_left heL (by linarith [hε.2])
    have h2 : ε / (1 + M) ^ 3 ≤ ε * s := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left heP hε.1.le
    linarith
  obtain ⟨hq0, hgq⟩ := qEps_spec hε hs
  by_contra hgt
  push Not at hgt
  have := strictAntiOn_gEps hε (mem_Ici.mpr hM0) (mem_Ici.mpr hq0.le) hgt
  linarith

private lemma measurable_qEps (ε : ℝ) : Measurable (qEps ε) := by
  by_cases hε : ε ∈ Ioo (0 : ℝ) 1
  · have hanti : AntitoneOn (qEps ε) (Ioo 0 1) := (strictAntiOn_qEps hε).antitoneOn
    have hmeas_on : ∀ c : ℝ, MeasurableSet {s ∈ Ioo (0 : ℝ) 1 | qEps ε s ≤ c} := by
      intro c
      let S := {s ∈ Ioo (0 : ℝ) 1 | qEps ε s ≤ c}
      have hord : OrdConnected S := by
        refine ⟨fun a ha b hb x hx => ⟨⟨lt_of_lt_of_le ha.1.1 hx.1, lt_of_le_of_lt hx.2 hb.1.2⟩, ?_⟩⟩
        exact (hanti ha.1 ⟨lt_of_lt_of_le ha.1.1 hx.1, lt_of_le_of_lt hx.2 hb.1.2⟩ hx.1).trans ha.2
      exact hord.measurableSet
    refine measurable_of_Iic fun c => ?_
    have hsplit : qEps ε ⁻¹' Iic c =
        {s ∈ Ioo (0 : ℝ) 1 | qEps ε s ≤ c} ∪
          (if 0 ≤ c then (Ioo (0 : ℝ) 1)ᶜ else ∅) := by
      ext s
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · constructor
        · intro hsc; exact Or.inl ⟨hs, hsc⟩
        · rintro (⟨_, hsc⟩ | h2)
          · exact hsc
          · split_ifs at h2 with hc
            · exact absurd hs h2
            · cases h2
      · have h0 : qEps ε s = 0 := by unfold qEps; rw [dif_neg (fun h => hs h.2)]
        constructor
        · intro hsc
          rw [mem_preimage, mem_Iic, h0] at hsc
          exact Or.inr (by rw [if_pos hsc]; exact hs)
        · rintro (⟨hs', _⟩ | h2)
          · exact absurd hs' hs
          · by_cases hc : 0 ≤ c
            · rw [mem_preimage, mem_Iic, h0]; exact hc
            · rw [if_neg hc] at h2; cases h2
    rw [hsplit]
    refine (hmeas_on c).union ?_
    split_ifs
    · exact measurableSet_Ioo.compl
    · exact MeasurableSet.empty
  · have heq : qEps ε = fun _ => 0 := by ext s; unfold qEps; rw [dif_neg (fun h => hε h.1)]
    rw [heq]; exact measurable_const

private noncomputable def QEps (ε u : ℝ) : ℝ :=
  if u < 1 / 2 then -qEps ε (2 * u)
  else if 1 / 2 < u then qEps ε (2 * (1 - u))
  else 0

private lemma measurable_QEps (ε : ℝ) : Measurable (QEps ε) := by
  unfold QEps
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (((measurable_qEps ε).comp (measurable_const.mul measurable_id)).neg) ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_qEps ε).comp (measurable_const.mul (measurable_const.sub measurable_id)))
    measurable_const

private lemma map_QEps_eq {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (lam0.map (QEps ε)).map e1Equiv.symm = convexComb rhoMeas muMeas ε := by
  let f : ℝ → ℝ := fun x => (1 - ε) * fLap x + ε * fPar x
  let F : ℝ → ℝ := fun x => (1 - ε) * cdfLap x + ε * cdfPar x
  have h1e : 0 < 1 - ε := by linarith [hε.2]
  have hf_meas : Measurable f :=
    (measurable_const.mul continuous_fLap.measurable).add
      (measurable_const.mul continuous_fPar.measurable)
  have hf_nn : ∀ x, 0 ≤ f x := fun x =>
    add_nonneg (mul_nonneg h1e.le (fLap_nonneg x)) (mul_nonneg hε.1.le (fPar_nonneg x))
  have hf_int : Integrable f volume :=
    (fLap_props.1.const_mul (1 - ε)).add (fPar_props.1.const_mul ε)
  have hF_eq : ∀ a : ℝ, ∫ x in Iic a, f x = F a := fun a => by
    dsimp [f, F]
    rw [integral_add (fLap_props.1.integrableOn.const_mul _) (fPar_props.1.integrableOn.const_mul _),
      integral_const_mul, integral_const_mul, fLap_props.2.2 a, fPar_props.2.2 a]
  have hF_mem : ∀ a : ℝ, F a ∈ Ioo (0 : ℝ) 1 := fun a => by
    have hL := cdfLap_mem_Ioo a
    have hP := cdfPar_mem_Ioo a
    exact ⟨by dsimp [F]; nlinarith [hL.1, hP.1, hε.1, h1e],
      by dsimp [F]; nlinarith [hL.2, hP.2, hε.1, h1e]⟩
  have hF_mono : StrictMono F := fun a b hab => by
    dsimp [F]
    have h1 := mul_lt_mul_of_pos_left (strictMono_cdfLap hab) h1e
    have h2 := mul_lt_mul_of_pos_left (strictMono_cdfPar hab) hε.1
    linarith
  have hFQ : ∀ u ∈ Ioo (0 : ℝ) 1, F (QEps ε u) = u := by
    intro u ⟨hu0, hu1⟩
    unfold QEps
    split_ifs with h1 h2
    · have hs : 2 * u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      obtain ⟨hq0, hgq⟩ := qEps_spec hε hs
      have hneg : -qEps ε (2 * u) < 0 := neg_lt_zero.mpr hq0
      dsimp [F]
      rw [cdfLap, if_pos hneg, cdfPar, if_pos hneg]
      have : (1 - ε) * (1 / 2 * Real.exp (-qEps ε (2 * u))) +
          ε * (1 / 2 / (1 - -qEps ε (2 * u)) ^ 3) = (1 / 2) * gEps ε (qEps ε (2 * u)) := by
        unfold gEps; ring
      rw [this, hgq]; ring
    · have hs : 2 * (1 - u) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      obtain ⟨hq0, hgq⟩ := qEps_spec hε hs
      dsimp [F]
      rw [cdfLap, if_neg (not_lt.mpr hq0.le), cdfPar, if_neg (not_lt.mpr hq0.le)]
      have : (1 - ε) * (1 - 1 / 2 * Real.exp (-qEps ε (2 * (1 - u)))) +
          ε * (1 - 1 / 2 / (1 + qEps ε (2 * (1 - u))) ^ 3) =
          1 - (1 / 2) * gEps ε (qEps ε (2 * (1 - u))) := by
        unfold gEps; ring
      rw [this, hgq]; ring
    · have hu : u = 1 / 2 := by linarith
      subst hu; dsimp [F]; norm_num [cdfLap, cdfPar]; ring
  rw [map_quantile_eq hf_meas hf_nn hf_int hF_eq hF_mem hF_mono (measurable_QEps ε) hFQ]
  unfold measOf convexComb rhoMeas muMeas
  have hfn : (fun p : E1 => ENNReal.ofReal (f (p 0))) =
      (fun p : E1 => ENNReal.ofReal (1 - ε) * ENNReal.ofReal (fLap (p 0))) +
        (fun p : E1 => ENNReal.ofReal ε * ENNReal.ofReal (fPar (p 0))) := by
    ext p; dsimp [f]
    rw [ENNReal.ofReal_add (mul_nonneg h1e.le (fLap_nonneg _)) (mul_nonneg hε.1.le (fPar_nonneg _)),
      ENNReal.ofReal_mul h1e.le, ENNReal.ofReal_mul hε.1.le]
  have hm1 : Measurable (fun p : E1 => ENNReal.ofReal (fLap (p 0))) :=
    (continuous_fLap.measurable.comp e1Equiv.measurable).ennreal_ofReal
  have hm2 : Measurable (fun p : E1 => ENNReal.ofReal (fPar (p 0))) :=
    (continuous_fPar.measurable.comp e1Equiv.measurable).ennreal_ofReal
  calc volume.withDensity (fun p : E1 => ENNReal.ofReal (f (p 0)))
      = volume.withDensity ((fun p : E1 => ENNReal.ofReal (1 - ε) * ENNReal.ofReal (fLap (p 0))) +
          (fun p : E1 => ENNReal.ofReal ε * ENNReal.ofReal (fPar (p 0)))) := by rw [hfn]
    _ = volume.withDensity (fun p : E1 => ENNReal.ofReal (1 - ε) * ENNReal.ofReal (fLap (p 0))) +
          volume.withDensity (fun p : E1 => ENNReal.ofReal ε * ENNReal.ofReal (fPar (p 0))) :=
        withDensity_add_left (hm1.const_mul _) _
    _ = ENNReal.ofReal (1 - ε) • volume.withDensity (fun p : E1 => ENNReal.ofReal (fLap (p 0))) +
          ENNReal.ofReal ε • volume.withDensity (fun p : E1 => ENNReal.ofReal (fPar (p 0))) := by
        ext s hs
        simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs,
          lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]

/-- Integrability of `qLap^2` and `qPar^2` on `(0, 1)`. -/
private lemma integrableOn_qPar_sq : IntegrableOn (fun s : ℝ => qPar s ^ 2) (Ioo 0 1) volume := by
  have hrpow : IntegrableOn (fun s : ℝ => s ^ (-(2 / 3 : ℝ))) (Ioo 0 1) volume := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := -(2 / 3 : ℝ)) (by norm_num)).1
    exact this.mono_set Ioo_subset_Ioc_self
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) volume := by
    exact integrableOn_const (by simp)
  have hdom : IntegrableOn (fun s : ℝ => 2 * s ^ (-(2 / 3 : ℝ)) + 2 * 1) (Ioo 0 1) volume :=
    (hrpow.const_mul 2).add (h1.const_mul 2)
  have hmeas : AEStronglyMeasurable (fun s : ℝ => qPar s ^ 2) (volume.restrict (Ioo 0 1)) := by
    unfold qPar; exact (((measurable_id.pow_const _).sub measurable_const).pow_const 2).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold qPar
  have hsq : (s ^ (-(1 / 3 : ℝ))) ^ 2 = s ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]; norm_num
  nlinarith [sq_nonneg (s ^ (-(1 / 3 : ℝ)) + 1), hsq]

private lemma log_le_rpow_of_pos {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    Real.log t ≤ (1 / p) * t ^ p := by
  have h1 : Real.log (t ^ p) ≤ t ^ p := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht p)).trans (by linarith)
  rw [Real.log_rpow ht] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
  exact h1

private lemma integrableOn_qLap_sq : IntegrableOn (fun s : ℝ => qLap s ^ 2) (Ioo 0 1) volume := by
  have hrpow : IntegrableOn (fun s : ℝ => s ^ (-(2 / 3 : ℝ))) (Ioo 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := -(2 / 3 : ℝ)) (by norm_num)).1.mono_set Ioo_subset_Ioc_self
  have hmeas : AEStronglyMeasurable (fun s : ℝ => qLap s ^ 2) (volume.restrict (Ioo 0 1)) := by
    unfold qLap; fun_prop
  refine (hrpow.const_mul 9).mono' hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hnn : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs.1.le hs.2.le)
  have hlog : -Real.log s ≤ 3 * s ^ (-(1 / 3 : ℝ)) := by
    have := log_le_rpow_of_pos (inv_pos.mpr hs.1) (by norm_num : (0 : ℝ) < 1 / 3)
    rw [Real.log_inv, Real.inv_rpow hs.1.le, ← Real.rpow_neg hs.1.le] at this
    simpa using this
  have hsq : (s ^ (-(1 / 3 : ℝ))) ^ 2 = s ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]; norm_num
  unfold qLap
  nlinarith [Real.rpow_pos_of_pos hs.1 (-(1 / 3 : ℝ))]

private lemma integrableOn_comp_two_mul {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1) volume) :
    IntegrableOn (fun u : ℝ => g (2 * u)) (Ioo 0 (1 / 2)) volume := by
  have hpre : (fun u : ℝ => (2 : ℝ) * u) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) := by
    ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hmap : Measure.map (fun u : ℝ => (2 : ℝ) * u) (volume.restrict (Ioo (0 : ℝ) (1 / 2))) =
      ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Ioo (0 : ℝ) 1) := by
    have hme : MeasurableEmbedding (fun u : ℝ => (2 : ℝ) * u) :=
      (Homeomorph.mulLeft₀ (2 : ℝ) (by norm_num)).measurableEmbedding
    ext s hs
    rw [Measure.map_apply hme.measurable hs, Measure.restrict_apply (hme.measurable hs),
      ← hpre, ← Set.preimage_inter, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    norm_num
  have hint_smul : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (Ioo (0 : ℝ) 1)) :=
    hg.smul_measure (by simp)
  rw [← hmap] at hint_smul
  exact (integrable_map_measure hint_smul.aestronglyMeasurable (by fun_prop)).mp hint_smul

private lemma integrableOn_symm_of {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1) volume) :
    IntegrableOn
      (fun u : ℝ => if u < 1 / 2 then g (2 * u) else if 1 / 2 < u then g (2 * (1 - u)) else 0)
      (Ioo 0 1) volume := by
  set h : ℝ → ℝ := fun u =>
    if u < 1 / 2 then g (2 * u) else if 1 / 2 < u then g (2 * (1 - u)) else 0
  have hb : IntegrableOn (fun u : ℝ => g (2 * u)) (Ioo 0 (1 / 2)) volume :=
    integrableOn_comp_two_mul hg
  have hL : IntegrableOn h (Ioo 0 (1 / 2)) volume :=
    hb.congr_fun (fun u hu => (if_pos hu.2).symm) measurableSet_Ioo
  have hmp : MeasurePreserving (fun u : ℝ => (1 : ℝ) - u) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_sub_left volume 1
  have himg2 : (fun u : ℝ => (1 : ℝ) - u) ⁻¹' Ioo 0 (1 / 2) = Ioo (1 / 2) 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hme_sub : MeasurableEmbedding (fun u : ℝ => (1 : ℝ) - u) :=
    ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (1 : ℝ))).measurableEmbedding
  have h3 : IntegrableOn ((fun v : ℝ => g (2 * v)) ∘ (fun u : ℝ => 1 - u)) ((fun u : ℝ => 1 - u) ⁻¹' Ioo 0 (1 / 2)) volume :=
    (hmp.integrableOn_comp_preimage hme_sub).mpr hb
  rw [himg2] at h3
  have hR : IntegrableOn h (Ioo (1 / 2) 1) volume :=
    h3.congr_fun (fun u hu => by
      dsimp [h, Function.comp]; rw [if_neg (not_lt.mpr hu.1.le), if_pos hu.1]) measurableSet_Ioo
  have hae : (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    have hdiff : Ioo (0 : ℝ) 1 \ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) = {(1 / 2 : ℝ)} := by
      ext u
      constructor
      · rintro ⟨⟨h0, h1⟩, hnot⟩
        show u = 1 / 2
        by_cases hlt : u < 1 / 2
        · exact absurd (Or.inl ⟨h0, hlt⟩) hnot
        · by_cases hgt : 1 / 2 < u
          · exact absurd (Or.inr ⟨hgt, h1⟩) hnot
          · linarith
      · intro hu; rw [mem_singleton_iff.mp hu]
        exact ⟨by norm_num, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith⟩
    have hsub : (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1) \ Ioo 0 1 = ∅ :=
      sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right (by norm_num))
        (Ioo_subset_Ioo_left (by norm_num)))
    exact ae_eq_set.mpr ⟨by rw [hsub, measure_empty], by rw [hdiff, Real.volume_singleton]⟩
  exact (hL.union hR).congr_set_ae hae.symm

private lemma symm_integral_eq {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1) volume) :
    ∫ u in Ioo (0 : ℝ) 1,
        (if u < 1 / 2 then g (2 * u) else if 1 / 2 < u then g (2 * (1 - u)) else 0) =
      ∫ s in Ioo (0 : ℝ) 1, g s := by
  set h : ℝ → ℝ := fun u =>
    if u < 1 / 2 then g (2 * u) else if 1 / 2 < u then g (2 * (1 - u)) else 0
  have hint := integrableOn_symm_of hg
  have hL_eq : ∫ u in Ioo (0 : ℝ) (1 / 2), h u = (1 / 2 : ℝ) * ∫ s in Ioo (0 : ℝ) 1, g s := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun u hu => if_pos hu.2,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_comp_mul_left (fun s => g s) (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [mul_zero, smul_eq_mul]
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
    ring
  have hR_eq : ∫ u in Ioo (1 / 2 : ℝ) 1, h u = (1 / 2 : ℝ) * ∫ s in Ioo (0 : ℝ) 1, g s := by
    have hcongr : ∫ u in Ioo (1 / 2 : ℝ) 1, h u = ∫ u in Ioo (1 / 2 : ℝ) 1, g ((-2 : ℝ) * u + 2) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu => by
        dsimp [h]; rw [if_neg (not_lt.mpr hu.1.le), if_pos hu.1]; congr 1; ring
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_mul_add (fun s => g s) (by norm_num : (-2 : ℝ) ≠ 0)]
    rw [show (-2 : ℝ) * (1 / 2) + 2 = 1 by norm_num, show (-2 : ℝ) * 1 + 2 = 0 by norm_num,
      intervalIntegral.integral_symm, smul_eq_mul,
      intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc]
    ring
  have hL_int : IntegrableOn h (Ioo 0 (1 / 2)) volume :=
    hint.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have hR_int : IntegrableOn h (Ioo (1 / 2) 1) volume :=
    hint.mono_set (Ioo_subset_Ioo_left (by norm_num))
  have hae : (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    have hdiff : Ioo (0 : ℝ) 1 \ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) = {(1 / 2 : ℝ)} := by
      ext u
      constructor
      · rintro ⟨⟨h0, h1⟩, hnot⟩
        show u = 1 / 2
        by_cases hlt : u < 1 / 2
        · exact absurd (Or.inl ⟨h0, hlt⟩) hnot
        · by_cases hgt : 1 / 2 < u
          · exact absurd (Or.inr ⟨hgt, h1⟩) hnot
          · linarith
      · intro hu; rw [mem_singleton_iff.mp hu]
        exact ⟨by norm_num, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith⟩
    have hsub : (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1) \ Ioo 0 1 = ∅ :=
      sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right (by norm_num))
        (Ioo_subset_Ioo_left (by norm_num)))
    exact ae_eq_set.mpr ⟨by rw [hsub, measure_empty], by rw [hdiff, Real.volume_singleton]⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) :=
    Set.disjoint_left.mpr fun u hu1 hu2 => not_lt.mpr hu2.1.le hu1.2
  rw [← setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioo hL_int hR_int,
    hL_eq, hR_eq]
  ring

private lemma integrableOn_diff_eps_sq {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s : ℝ => (qPar s - qEps ε s) ^ 2) (Ioo 0 1) volume := by
  have hdom : IntegrableOn (fun s : ℝ => 4 * qPar s ^ 2 + 4 * qLap s ^ 2) (Ioo 0 1) volume :=
    (integrableOn_qPar_sq.const_mul 4).add (integrableOn_qLap_sq.const_mul 4)
  have hmeas : Measurable (fun s : ℝ => (qPar s - qEps ε s) ^ 2) := by
    unfold qPar
    exact (((measurable_id.pow_const _).sub measurable_const).sub (measurable_qEps ε)).pow_const 2
  refine hdom.mono' hmeas.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hq0 : 0 ≤ qEps ε s := (qEps_spec hε hs).1.le
  have hqle : qEps ε s ≤ max (qLap s) (qPar s) := qEps_le_max hε hs
  have hqsq : qEps ε s ^ 2 ≤ qLap s ^ 2 + qPar s ^ 2 := by
    rcases le_total (qLap s) (qPar s) with h | h
    · rw [max_eq_right h] at hqle
      nlinarith [sq_nonneg (qLap s)]
    · rw [max_eq_left h] at hqle
      nlinarith [sq_nonneg (qPar s)]
  nlinarith [sq_nonneg (qPar s + qEps ε s)]

private lemma integrableOn_diff_lap_sq :
    IntegrableOn (fun s : ℝ => (qPar s - qLap s) ^ 2) (Ioo 0 1) volume := by
  have hdom : IntegrableOn (fun s : ℝ => 2 * qPar s ^ 2 + 2 * qLap s ^ 2) (Ioo 0 1) volume :=
    (integrableOn_qPar_sq.const_mul 2).add (integrableOn_qLap_sq.const_mul 2)
  have hmeas : Measurable (fun s : ℝ => (qPar s - qLap s) ^ 2) := by
    unfold qPar qLap
    exact (((measurable_id.pow_const _).sub measurable_const).sub
      measurable_id.log.neg).pow_const 2
  refine hdom.mono' hmeas.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (qPar s + qLap s)]

private lemma coupling_lintegral_le {ν : Measure E1} {Q : ℝ → ℝ}
    (hQ : Measurable Q) (hmap : (lam0.map Q).map e1Equiv.symm = ν) :
    (⨅ (π : Measure (E1 × E1)) (_ : IsCoupling muMeas ν π),
      ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π) ≤
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((QPar u - Q u) ^ 2) := by
  let pair : ℝ → E1 × E1 := fun u => (e1Equiv.symm (QPar u), e1Equiv.symm (Q u))
  have hpair : Measurable pair :=
    (e1Equiv.symm.measurable.comp measurable_QPar).prodMk (e1Equiv.symm.measurable.comp hQ)
  let π : Measure (E1 × E1) := lam0.map pair
  have hcoup : IsCoupling muMeas ν π := by
    constructor
    · rw [Measure.map_map measurable_fst hpair, ← map_QPar_eq,
        Measure.map_map e1Equiv.symm.measurable measurable_QPar]; rfl
    · rw [Measure.map_map measurable_snd hpair, ← hmap,
        Measure.map_map e1Equiv.symm.measurable hQ]; rfl
  refine le_trans (iInf₂_le π hcoup) (le_of_eq ?_)
  rw [lintegral_map (by fun_prop) hpair, lam0]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  simp [pair, dist_sq_e1, e1Equiv_symm_apply]

private lemma w2Sq_eps_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    w2Sq muMeas (convexComb rhoMeas muMeas ε) ≤
      ∫ s in Ioo (0 : ℝ) 1, (qPar s - qEps ε s) ^ 2 := by
  have hle := coupling_lintegral_le (measurable_QEps ε) (map_QEps_eq hε)
  set g : ℝ → ℝ := fun s => (qPar s - qEps ε s) ^ 2
  set h : ℝ → ℝ := fun u =>
    if u < 1 / 2 then g (2 * u) else if 1 / 2 < u then g (2 * (1 - u)) else 0
  have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1, (QPar u - QEps ε u) ^ 2 = h u := by
    intro u ⟨hu0, hu1⟩
    dsimp [h, g]; unfold QPar QEps qPar
    by_cases hlt : u < 1 / 2
    · rw [if_pos hlt.le, if_pos hlt, if_pos hlt]; ring
    · by_cases hgt : 1 / 2 < u
      · rw [if_neg (not_le.mpr hgt), if_neg hlt, if_pos hgt, if_neg hlt, if_pos hgt]
      · have hu : u = 1 / 2 := by linarith
        subst hu; norm_num
  have hlint : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((QPar u - QEps ε u) ^ 2) =
      ENNReal.ofReal (∫ s in Ioo (0 : ℝ) 1, g s) := by
    have h1 : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((QPar u - QEps ε u) ^ 2) =
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (h u) :=
      setLIntegral_congr_fun measurableSet_Ioo fun u hu => by rw [hcongr u hu]
    have hint_u : IntegrableOn (fun u => (QPar u - QEps ε u) ^ 2) (Ioo 0 1) volume :=
      (integrableOn_symm_of (integrableOn_diff_eps_sq hε)).congr_fun
        (fun u hu => (hcongr u hu).symm) measurableSet_Ioo
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    exact symm_integral_eq (integrableOn_diff_eps_sq hε)
  rw [hlint] at hle
  have hnn : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, g s :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
  unfold w2Sq
  exact (ENNReal.toReal_le_of_le_ofReal hnn hle)

private lemma integrableOn_QPar_sq : IntegrableOn (fun u : ℝ => QPar u ^ 2) (Ioo 0 1) volume := by
  refine (integrableOn_symm_of integrableOn_qPar_sq).congr_fun (fun u ⟨hu0, hu1⟩ => ?_)
    measurableSet_Ioo
  dsimp; unfold QPar qPar
  by_cases hlt : u < 1 / 2
  · rw [if_pos hlt, if_pos hlt.le]; ring
  · by_cases hgt : 1 / 2 < u
    · rw [if_neg hlt, if_pos hgt, if_neg (not_le.mpr hgt)]
    · have hu : u = 1 / 2 := by linarith
      subst hu; norm_num

private lemma integrableOn_QLap_sq : IntegrableOn (fun u : ℝ => QLap u ^ 2) (Ioo 0 1) volume := by
  refine (integrableOn_symm_of integrableOn_qLap_sq).congr_fun (fun u ⟨hu0, hu1⟩ => ?_)
    measurableSet_Ioo
  dsimp; unfold QLap qLap
  by_cases hlt : u < 1 / 2
  · rw [if_pos hlt, if_pos hlt.le]; ring
  · by_cases hgt : 1 / 2 < u
    · rw [if_neg hlt, if_pos hgt, if_neg (not_le.mpr hgt)]
    · have hu : u = 1 / 2 := by linarith
      subst hu; norm_num

private lemma w2Sq_rho_ge :
    ∫ s in Ioo (0 : ℝ) 1, (qPar s - qLap s) ^ 2 ≤ w2Sq muMeas rhoMeas := by
  let T : ℝ → ℝ := fun x => QPar (cdfLap x)
  have hT_cont : Continuous T :=
    continuousOn_QPar.comp_continuous continuous_cdfLap cdfLap_mem_Ioo
  have hT_mono : Monotone T := fun a b hab =>
    monotoneOn_QPar (cdfLap_mem_Ioo a) (cdfLap_mem_Ioo b) (strictMono_cdfLap.monotone hab)
  have hT0 : T 0 = 0 := by dsimp [T]; norm_num [cdfLap, QPar]
  let Ufn : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, T t
  let Vfn : ℝ → ℝ := fun y => y * QLap (cdfPar y) - Ufn (QLap (cdfPar y))
  have hU_cont : Continuous Ufn :=
    intervalIntegral.continuous_primitive (fun a b => hT_cont.intervalIntegrable a b) 0
  have hV_cont : Continuous Vfn := by
    have hQ : Continuous (fun y => QLap (cdfPar y)) :=
      continuousOn_QLap.comp_continuous continuous_cdfPar cdfPar_mem_Ioo
    exact (continuous_id.mul hQ).sub (hU_cont.comp hQ)
  have hU_bound : ∀ x : ℝ, |Ufn x| ≤ |x| * |T x| := by
    intro x
    dsimp [Ufn]
    have hle : ∀ t ∈ Set.uIoc 0 x, ‖T t‖ ≤ |T x| := by
      intro t ht
      rw [Real.norm_eq_abs]
      rcases le_total 0 x with hx | hx
      · rw [Set.uIoc_of_le hx] at ht
        have h1 : 0 ≤ T t := hT0 ▸ hT_mono ht.1.le
        have h2 : T t ≤ T x := hT_mono ht.2
        rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [Set.uIoc_of_ge hx] at ht
        have h1 : T t ≤ 0 := hT0 ▸ hT_mono ht.2
        have h2 : T x ≤ T t := hT_mono ht.1.le
        rw [abs_of_nonpos h1, abs_of_nonpos (h2.trans h1)]; linarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [Real.norm_eq_abs, sub_zero, mul_comm] at this
    exact this
  have hyoung : ∀ x y : ℝ, x * y ≤ Ufn x + Vfn y := by
    intro x y
    set x₀ := QLap (cdfPar y)
    have hTx₀ : T x₀ = y := by
      dsimp [T, x₀]; rw [cdfLap_QLap (cdfPar_mem_Ioo y), QPar_cdfPar]
    suffices y * (x - x₀) ≤ Ufn x - Ufn x₀ by dsimp [Vfn]; change _ ≤ Ufn x + (y * x₀ - Ufn x₀); linarith
    have hdiff : Ufn x - Ufn x₀ = ∫ t in x₀..x, T t := by
      dsimp [Ufn]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hT_cont.intervalIntegrable 0 x₀) (hT_cont.intervalIntegrable x₀ x)]
      ring
    rw [hdiff]
    rcases le_total x₀ x with hle | hle
    · calc y * (x - x₀) = ∫ _ in x₀..x, y := by simp [mul_comm]
        _ ≤ ∫ t in x₀..x, T t :=
            intervalIntegral.integral_mono_on hle (intervalIntegrable_const)
              (hT_cont.intervalIntegrable x₀ x) (fun t ht => hTx₀ ▸ hT_mono ht.1)
    · rw [intervalIntegral.integral_symm]
      have : ∫ t in x..x₀, T t ≤ ∫ _ in x..x₀, y :=
        intervalIntegral.integral_mono_on hle (hT_cont.intervalIntegrable x x₀)
          intervalIntegrable_const (fun t ht => hTx₀ ▸ hT_mono ht.2)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
  let phi : ℝ → ℝ := fun x => x ^ 2 - 2 * Ufn x
  let psi : ℝ → ℝ := fun y => y ^ 2 - 2 * Vfn y
  have hphi_cont : Continuous phi := (continuous_id.pow 2).sub (continuous_const.mul hU_cont)
  have hpsi_cont : Continuous psi := (continuous_id.pow 2).sub (continuous_const.mul hV_cont)
  have hdual : ∀ y x : ℝ, psi y + phi x ≤ (y - x) ^ 2 := fun y x => by
    dsimp [phi, psi]; linarith [hyoung x y]
  have hdual_eq : ∀ u ∈ Ioo (0 : ℝ) 1, psi (QPar u) + phi (QLap u) = (QPar u - QLap u) ^ 2 := by
    intro u hu
    dsimp [phi, psi, Vfn]
    rw [cdfPar_QPar hu]; ring
  have hphi_u : IntegrableOn (fun u => phi (QLap u)) (Ioo 0 1) volume := by
    have hdom : IntegrableOn (fun u => 2 * QLap u ^ 2 + QPar u ^ 2) (Ioo 0 1) volume :=
      (integrableOn_QLap_sq.const_mul 2).add integrableOn_QPar_sq
    refine hdom.mono' (hphi_cont.measurable.comp measurable_QLap).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
    rw [Real.norm_eq_abs]
    have hUb := hU_bound (QLap u)
    have hT_eq : T (QLap u) = QPar u := by dsimp [T]; rw [cdfLap_QLap hu]
    rw [hT_eq] at hUb
    have hprod : 2 * (|QLap u| * |QPar u|) ≤ QLap u ^ 2 + QPar u ^ 2 := by
      nlinarith [sq_nonneg (|QLap u| - |QPar u|), sq_abs (QLap u), sq_abs (QPar u)]
    dsimp [phi]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith)
  have hpsi_u : IntegrableOn (fun u => psi (QPar u)) (Ioo 0 1) volume := by
    have hdom : IntegrableOn (fun u => 3 * QPar u ^ 2 + 2 * QLap u ^ 2) (Ioo 0 1) volume :=
      (integrableOn_QPar_sq.const_mul 3).add (integrableOn_QLap_sq.const_mul 2)
    refine hdom.mono' (hpsi_cont.measurable.comp measurable_QPar).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
    rw [Real.norm_eq_abs]
    have hV_eq : Vfn (QPar u) = QPar u * QLap u - Ufn (QLap u) := by
      dsimp [Vfn]; rw [cdfPar_QPar hu]
    have hUb := hU_bound (QLap u)
    have hT_eq : T (QLap u) = QPar u := by dsimp [T]; rw [cdfLap_QLap hu]
    rw [hT_eq] at hUb
    have hVb : |Vfn (QPar u)| ≤ 2 * (|QLap u| * |QPar u|) := by
      rw [hV_eq]
      exact (abs_sub _ _).trans (by rw [abs_mul, mul_comm |QPar u|]; linarith)
    have hprod : 2 * (|QLap u| * |QPar u|) ≤ QLap u ^ 2 + QPar u ^ 2 := by
      nlinarith [sq_nonneg (|QLap u| - |QPar u|), sq_abs (QLap u), sq_abs (QPar u)]
    dsimp [psi]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith)
  have hm_phi0 : Measurable (fun p : E1 => phi (p 0)) := hphi_cont.measurable.comp e1Equiv.measurable
  have hm_psi0 : Measurable (fun p : E1 => psi (p 0)) := hpsi_cont.measurable.comp e1Equiv.measurable
  have hphi_rho : Integrable (fun p : E1 => phi (p 0)) rhoMeas := by
    rw [← map_QLap_eq, Measure.map_map e1Equiv.symm.measurable measurable_QLap]
    exact (integrable_map_measure hm_phi0.aestronglyMeasurable
      (e1Equiv.symm.measurable.comp measurable_QLap).aemeasurable).mpr hphi_u
  have hpsi_mu : Integrable (fun p : E1 => psi (p 0)) muMeas := by
    rw [← map_QPar_eq, Measure.map_map e1Equiv.symm.measurable measurable_QPar]
    exact (integrable_map_measure hm_psi0.aestronglyMeasurable
      (e1Equiv.symm.measurable.comp measurable_QPar).aemeasurable).mpr hpsi_u
  set I := ∫ s in Ioo (0 : ℝ) 1, (qPar s - qLap s) ^ 2
  have hsum_eq : ∫ p, psi (p 0) ∂muMeas + ∫ p, phi (p 0) ∂rhoMeas = I := by
    have h1 : ∫ p, psi (p 0) ∂muMeas = ∫ u in Ioo (0 : ℝ) 1, psi (QPar u) := by
      rw [← map_QPar_eq, Measure.map_map e1Equiv.symm.measurable measurable_QPar]
      exact integral_map (e1Equiv.symm.measurable.comp measurable_QPar).aemeasurable
        hm_psi0.aestronglyMeasurable
    have h2 : ∫ p, phi (p 0) ∂rhoMeas = ∫ u in Ioo (0 : ℝ) 1, phi (QLap u) := by
      rw [← map_QLap_eq, Measure.map_map e1Equiv.symm.measurable measurable_QLap]
      exact integral_map (e1Equiv.symm.measurable.comp measurable_QLap).aemeasurable
        hm_phi0.aestronglyMeasurable
    rw [h1, h2, ← integral_add hpsi_u hphi_u,
      setIntegral_congr_fun measurableSet_Ioo hdual_eq]
    have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1, (QPar u - QLap u) ^ 2 =
        (if u < 1 / 2 then (qPar (2 * u) - qLap (2 * u)) ^ 2
         else if 1 / 2 < u then (qPar (2 * (1 - u)) - qLap (2 * (1 - u))) ^ 2 else 0) := by
      intro u ⟨hu0, hu1⟩
      unfold QPar QLap qPar qLap
      by_cases hlt : u < 1 / 2
      · rw [if_pos hlt.le, if_pos hlt.le, if_pos hlt]; ring
      · by_cases hgt : 1 / 2 < u
        · rw [if_neg (not_le.mpr hgt), if_neg (not_le.mpr hgt), if_neg hlt, if_pos hgt]
        · have hu : u = 1 / 2 := by linarith
          subst hu; norm_num
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    exact symm_integral_eq integrableOn_diff_lap_sq
  have hinf_ge : ENNReal.ofReal I ≤
      ⨅ (π : Measure (E1 × E1)) (_ : IsCoupling muMeas rhoMeas π),
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π := by
    refine le_iInf₂ fun π ⟨hfst, hsnd⟩ => ?_
    by_cases hfin : (∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π) = ⊤
    · rw [hfin]; exact le_top
    · have hcost_int : Integrable (fun z : E1 × E1 => dist z.1 z.2 ^ 2) π := by
        refine ⟨(by fun_prop), ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        convert lt_top_iff_ne_top.mpr hfin using 1
        refine lintegral_congr fun z => ?_
        have hnn : 0 ≤ dist z.1 z.2 ^ 2 := sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hm_psi : Measurable (fun p : E1 => psi (p 0)) := hpsi_cont.measurable.comp e1Equiv.measurable
      have hm_phi : Measurable (fun p : E1 => phi (p 0)) := hphi_cont.measurable.comp e1Equiv.measurable
      have h1_int : Integrable (fun z : E1 × E1 => psi (z.1 0)) π := by
        have h := hpsi_mu; rw [← hfst] at h
        exact (integrable_map_measure hm_psi.aestronglyMeasurable measurable_fst.aemeasurable).mp h
      have h2_int : Integrable (fun z : E1 × E1 => phi (z.2 0)) π := by
        have h := hphi_rho; rw [← hsnd] at h
        exact (integrable_map_measure hm_phi.aestronglyMeasurable measurable_snd.aemeasurable).mp h
      have hle_int : I ≤ ∫ z, dist z.1 z.2 ^ 2 ∂π := by
        have hi1 : ∫ p, psi (p 0) ∂muMeas = ∫ z, psi (z.1 0) ∂π := by
          rw [← hfst]; exact integral_map measurable_fst.aemeasurable hm_psi.aestronglyMeasurable
        have hi2 : ∫ p, phi (p 0) ∂rhoMeas = ∫ z, phi (z.2 0) ∂π := by
          rw [← hsnd]; exact integral_map measurable_snd.aemeasurable hm_phi.aestronglyMeasurable
        calc I = ∫ p, psi (p 0) ∂muMeas + ∫ p, phi (p 0) ∂rhoMeas := hsum_eq.symm
          _ = ∫ z, psi (z.1 0) ∂π + ∫ z, phi (z.2 0) ∂π := by rw [hi1, hi2]
          _ = ∫ z, (psi (z.1 0) + phi (z.2 0)) ∂π := (integral_add h1_int h2_int).symm
          _ ≤ ∫ z, dist z.1 z.2 ^ 2 ∂π :=
              integral_mono (h1_int.add h2_int) hcost_int fun z => by
                rw [dist_sq_e1]; exact hdual (z.1 0) (z.2 0)
      rw [← ofReal_integral_eq_lintegral_ofReal hcost_int (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle_int
  have hinf_lt :
      (⨅ (π : Measure (E1 × E1)) (_ : IsCoupling muMeas rhoMeas π),
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π) < ⊤ := by
    refine lt_of_le_of_lt (coupling_lintegral_le measurable_QLap map_QLap_eq) ?_
    have hint_u : IntegrableOn (fun u => (QPar u - QLap u) ^ 2) (Ioo 0 1) volume := by
      refine (integrableOn_symm_of integrableOn_diff_lap_sq).congr_fun (fun u _ => ?_)
        measurableSet_Ioo
      dsimp; unfold QPar QLap qPar qLap
      by_cases hlt : u < 1 / 2
      · rw [if_pos hlt, if_pos hlt.le, if_pos hlt.le]; ring
      · by_cases hgt : 1 / 2 < u
        · rw [if_neg hlt, if_pos hgt, if_neg (not_le.mpr hgt), if_neg (not_le.mpr hgt)]
        · have hu : u = 1 / 2 := by linarith
          subst hu; norm_num
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  unfold w2Sq
  exact (ENNReal.ofReal_le_iff_le_toReal hinf_lt.ne).mp hinf_ge

/-- Asymptotic `-ε^{-1/4}` blowup of the difference quotient as `ε → 0⁺`. -/
private lemma exp_gt_cube {x : ℝ} (hx : 30 ≤ x) : (1 + x) ^ 3 < Real.exp x := by
  have h1 := exp_ge_quartic (by linarith : 0 ≤ x)
  have h2 : 24 * (1 + x) ^ 3 < x ^ 4 := by
    have : 24 * (1 + x) ^ 3 = 24 * x ^ 3 + 72 * x ^ 2 + 72 * x + 24 := by ring
    nlinarith [sq_nonneg x, mul_nonneg (show 0 ≤ x by linarith) (sq_nonneg x)]
  linarith

private lemma tail_order {ε s : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hs0 : 0 < s) (hs1 : s < Real.exp (-30)) :
    qLap s < qEps ε s ∧ qEps ε s < qPar s := by
  have hs : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨hs0, hs1.trans (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  obtain ⟨hq0, hgq⟩ := qEps_spec hε hs
  have hL30 : 30 < qLap s := by
    unfold qLap
    have : Real.log s < -30 := by
      simpa using Real.log_lt_log hs0 hs1
    linarith
  have heL : Real.exp (-qLap s) = s := by unfold qLap; rw [neg_neg, Real.exp_log hs0]
  have hgL : s < gEps ε (qLap s) := by
    have hcube := exp_gt_cube hL30.le
    have hinv : Real.exp (-qLap s) < 1 / (1 + qLap s) ^ 3 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) hcube
    unfold gEps
    have h2 : ε * s < ε / (1 + qLap s) ^ 3 := by
      have hm := mul_lt_mul_of_pos_left hinv hε.1
      rw [heL, mul_one_div] at hm; exact hm
    have h1 : (1 - ε) * Real.exp (-qLap s) = (1 - ε) * s := by rw [heL]
    linarith
  have hlt1 : qLap s < qEps ε s := by
    by_contra hle; push Not at hle
    have := (strictAntiOn_gEps hε).antitoneOn (mem_Ici.mpr hq0.le) (mem_Ici.mpr (by linarith)) hle
    linarith
  have hP30 : 30 < qPar s := by
    unfold qPar
    have h1 : Real.exp 10 < s ^ (-(1 / 3 : ℝ)) := by
      have : (Real.exp (-30)) ^ (-(1 / 3 : ℝ)) = Real.exp 10 := by
        rw [← Real.exp_mul]; norm_num
      rw [← this]
      exact Real.rpow_lt_rpow_of_neg hs0 hs1 (by norm_num)
    have h2 : (31 : ℝ) < Real.exp 10 := by
      have := exp_ge_quartic (by norm_num : (0 : ℝ) ≤ 10); norm_num at this; linarith
    linarith
  have heP : 1 / (1 + qPar s) ^ 3 = s := by
    unfold qPar
    have : 1 + (s ^ (-(1 / 3 : ℝ)) - 1) = s ^ (-(1 / 3 : ℝ)) := by ring
    rw [this, rpow_neg_third_cubed hs0, one_div, inv_inv]
  have hgP : gEps ε (qPar s) < s := by
    have hcube := exp_gt_cube hP30.le
    have hinv : Real.exp (-qPar s) < 1 / (1 + qPar s) ^ 3 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) hcube
    unfold gEps
    have h1 : (1 - ε) * Real.exp (-qPar s) < (1 - ε) * s := by
      have hm := mul_lt_mul_of_pos_left hinv (by linarith [hε.2] : 0 < 1 - ε)
      rwa [heP] at hm
    have h2 : ε / (1 + qPar s) ^ 3 = ε * s := by
      calc ε / (1 + qPar s) ^ 3 = ε * (1 / (1 + qPar s) ^ 3) := by ring
        _ = ε * s := by rw [heP]
    linarith
  have hlt2 : qEps ε s < qPar s := by
    by_contra hle; push Not at hle
    have := (strictAntiOn_gEps hε).antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr hq0.le) hle
    linarith
  exact ⟨hlt1, hlt2⟩

private lemma neg_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  rw [← Real.log_inv]
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have h2 : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma head_bound {ε s : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ (1 / 4) * Real.exp (-30))
    (hs0 : Real.exp (-30) ≤ s) (hs1 : s < 1) :
    (qPar s - qEps ε s) ^ 2 - (qPar s - qLap s) ^ 2 ≤
      8 * (Real.exp 10 + 32) * Real.exp 30 * ε := by
  have he30_lt1 : Real.exp (-30) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hε_mem : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs0
  have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hs_pos, hs1⟩
  obtain ⟨hq0, hgq⟩ := qEps_spec hε_mem hs_mem
  have h1e_pos : 0 < 1 - ε := by linarith
  -- Lower bound on qEps ε s: (1 - ε) exp(-q) ≤ s
  have hq_ge : qLap s - 2 * ε ≤ qEps ε s := by
    have h1 : (1 - ε) * Real.exp (-qEps ε s) ≤ s := by
      have hnn : 0 ≤ ε / (1 + qEps ε s) ^ 3 := by positivity
      unfold gEps at hgq; linarith
    have h2 : Real.exp (-qEps ε s) ≤ s / (1 - ε) := (le_div_iff₀ h1e_pos).mpr (by linarith)
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_div hs_pos.ne' h1e_pos.ne'] at h3
    have h4 := neg_log_one_sub_le hε0.le (by linarith)
    unfold qLap; linarith
  -- Upper bound on qEps ε s: s ≤ exp(-q) + ε
  have hq_le : qEps ε s ≤ qLap s + 2 * Real.exp 30 * ε := by
    have h1 : s - ε ≤ Real.exp (-qEps ε s) := by
      have hterm1 : (1 - ε) * Real.exp (-qEps ε s) ≤ Real.exp (-qEps ε s) :=
        mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)
      have hterm2 : ε / (1 + qEps ε s) ^ 3 ≤ ε :=
        div_le_self hε0.le (one_le_pow₀ (by linarith))
      unfold gEps at hgq; linarith
    have hts : ε / s ≤ Real.exp 30 * ε := by
      rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hε0.le
      have hinv : (Real.exp (-30))⁻¹ = Real.exp 30 := by rw [← Real.exp_neg, neg_neg]
      rw [← hinv]
      exact inv_anti₀ (Real.exp_pos _) hs0
    have hts_half : ε / s ≤ 1 / 2 := by
      have : Real.exp 30 * ((1 / 4) * Real.exp (-30)) = 1 / 4 := by
        rw [mul_left_comm, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 30]
    have hsub_eq : s - ε = s * (1 - ε / s) := by field_simp [hs_pos.ne']
    have hsub_pos : 0 < s - ε := by rw [hsub_eq]; exact mul_pos hs_pos (by linarith)
    have h3 := Real.log_le_log hsub_pos h1
    rw [Real.log_exp, hsub_eq, Real.log_mul hs_pos.ne' (by linarith)] at h3
    have h4 := neg_log_one_sub_le (div_nonneg hε0.le hs_pos.le) hts_half
    unfold qLap; linarith
  have hdiff_abs : |qEps ε s - qLap s| ≤ 2 * Real.exp 30 * ε := by
    have h1 : (1 : ℝ) ≤ Real.exp 30 := Real.one_le_exp (by norm_num)
    rw [abs_le]; constructor <;> nlinarith
  have hqL_le : qLap s ≤ 30 := by
    unfold qLap
    have := Real.log_le_log (Real.exp_pos _) hs0
    rw [Real.log_exp] at this; linarith
  have hqL_nn : 0 ≤ qLap s := neg_nonneg.mpr (Real.log_nonpos hs_pos.le hs1.le)
  have hqP_le : qPar s ≤ Real.exp 10 := by
    unfold qPar
    have h1 : s ^ (-(1 / 3 : ℝ)) ≤ (Real.exp (-30)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hs0 (by norm_num)
    have h2 : (Real.exp (-30)) ^ (-(1 / 3 : ℝ)) = Real.exp 10 := by
      rw [← Real.exp_mul]; norm_num
    linarith
  have hqP_nn : 0 ≤ qPar s := by
    unfold qPar
    have h1s : (1 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ s ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs_pos hs1.le (by norm_num)
    rw [Real.one_rpow] at h1s
    linarith
  have hqE_le : qEps ε s ≤ 32 := by
    have : Real.exp 30 * ((1 / 4) * Real.exp (-30)) = 1 / 4 := by
      rw [mul_left_comm, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 30]
  have hsum_abs : |2 * qPar s - qEps ε s - qLap s| ≤ 4 * (Real.exp 10 + 32) := by
    rw [abs_le]; constructor <;> linarith [Real.exp_pos 10]
  calc (qPar s - qEps ε s) ^ 2 - (qPar s - qLap s) ^ 2
      = -(qEps ε s - qLap s) * (2 * qPar s - qEps ε s - qLap s) := by ring
    _ ≤ |-(qEps ε s - qLap s) * (2 * qPar s - qEps ε s - qLap s)| := le_abs_self _
    _ = |qEps ε s - qLap s| * |2 * qPar s - qEps ε s - qLap s| := by rw [abs_mul, abs_neg]
    _ ≤ (2 * Real.exp 30 * ε) * (4 * (Real.exp 10 + 32)) :=
        mul_le_mul hdiff_abs hsum_abs (abs_nonneg _) (by positivity)
    _ = 8 * (Real.exp 10 + 32) * Real.exp 30 * ε := by ring

private lemma diff_quot_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ Real.exp (-2000)) :
    (w2Sq muMeas (convexComb rhoMeas muMeas ε) - w2Sq muMeas rhoMeas) / ε ≤
      8 * (Real.exp 10 + 32) * Real.exp 30 - (1 / 8) * ε ^ (-(1 / 4 : ℝ)) := by
  have hε_small : ε ≤ (1 / 4) * Real.exp (-30) := by
    have h1 : Real.exp (-2000) = Real.exp (-1970) * Real.exp (-30) := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (-1970) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp 1970; linarith
    rw [h1] at hε1
    exact hε1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hε_mem : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨hε0, hε1.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  set Δ : ℝ → ℝ := fun s => (qPar s - qEps ε s) ^ 2 - (qPar s - qLap s) ^ 2
  have hΔ_int : IntegrableOn Δ (Ioo 0 1) volume :=
    (integrableOn_diff_eps_sq hε_mem).sub integrableOn_diff_lap_sq
  have hw_le : w2Sq muMeas (convexComb rhoMeas muMeas ε) - w2Sq muMeas rhoMeas ≤
      ∫ s in Ioo (0 : ℝ) 1, Δ s := by
    rw [integral_sub (integrableOn_diff_eps_sq hε_mem) integrableOn_diff_lap_sq]
    linarith [w2Sq_eps_le hε_mem, w2Sq_rho_ge]
  set s₀ := Real.exp (-30)
  have hs₀_pos : 0 < s₀ := Real.exp_pos _
  have hs₀_lt1 : s₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsplit_set : Ioo (0 : ℝ) 1 = Ioo 0 s₀ ∪ Ico s₀ 1 :=
    (Ioo_union_Ico_eq_Ioo hs₀_pos hs₀_lt1.le).symm
  have hdisj : Disjoint (Ioo 0 s₀) (Ico s₀ 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2
  have hI1 : IntegrableOn Δ (Ioo 0 s₀) volume :=
    hΔ_int.mono_set (by rw [hsplit_set]; exact subset_union_left)
  have hI2 : IntegrableOn Δ (Ico s₀ 1) volume :=
    hΔ_int.mono_set (by rw [hsplit_set]; exact subset_union_right)
  set C₀ := 8 * (Real.exp 10 + 32) * Real.exp 30
  have hhead : ∫ s in Ico s₀ 1, Δ s ≤ C₀ * ε := by
    have hc : IntegrableOn (fun _ : ℝ => C₀ * ε) (Ico s₀ 1) volume := by
      exact integrableOn_const (by simp)
    calc ∫ s in Ico s₀ 1, Δ s
        ≤ ∫ _ in Ico s₀ 1, C₀ * ε :=
          setIntegral_mono_on hI2 hc measurableSet_Ico fun s hs =>
            head_bound hε0 hε_small hs.1 hs.2
      _ = (1 - s₀) * (C₀ * ε) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
            ENNReal.toReal_ofReal (by linarith)]
      _ ≤ 1 * (C₀ * ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = C₀ * ε := one_mul _
  -- Tail subinterval I_ε = ((1/2) ε^{5/4}, ε^{5/4}) ⊆ (0, s₀)
  set b := ε ^ (5 / 4 : ℝ)
  set a := (1 / 2 : ℝ) * b
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hε0 _
  have hb_lt_s₀ : b < s₀ := by
    calc b ≤ (Real.exp (-2000)) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow hε0.le hε1 (by norm_num)
      _ = Real.exp (-2500) := by rw [← Real.exp_mul]; norm_num
      _ < Real.exp (-30) := Real.exp_lt_exp.mpr (by norm_num)
  have hsub_ab : Ioo a b ⊆ Ioo 0 s₀ := fun s hs =>
    ⟨lt_trans (by positivity) hs.1, lt_trans hs.2 hb_lt_s₀⟩
  have hΔ_nonpos : ∀ s ∈ Ioo 0 s₀, Δ s ≤ 0 := fun s hs => by
    obtain ⟨h1, h2⟩ := tail_order hε_mem hs.1 hs.2
    dsimp [Δ]; nlinarith
  have hbig : (1000 : ℝ) ≤ ε ^ (-(1 / 24 : ℝ)) := by
    have h1 : (Real.exp (-2000)) ^ (-(1 / 24 : ℝ)) ≤ ε ^ (-(1 / 24 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hε0 hε1 (by norm_num)
    have h2 : (Real.exp (-2000)) ^ (-(1 / 24 : ℝ)) = Real.exp (250 / 3) := by
      rw [← Real.exp_mul]; norm_num
    have h3 : (1000 : ℝ) ≤ Real.exp (250 / 3) := by
      have := exp_ge_quartic (by norm_num : (0 : ℝ) ≤ 250 / 3); norm_num at this; linarith
    linarith
  have hΔ_ab : ∀ s ∈ Ioo a b, Δ s ≤ -(1 / 4 : ℝ) * ε ^ (-(1 / 2 : ℝ)) := by
    intro s hs
    have hs_pos : 0 < s := lt_trans (by positivity) hs.1
    have hs_s₀ : s < s₀ := lt_trans hs.2 hb_lt_s₀
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hs_pos, lt_trans hs_s₀ hs₀_lt1⟩
    obtain ⟨hq0, hgq⟩ := qEps_spec hε_mem hs_mem
    obtain ⟨_, hqE_lt_qP⟩ := tail_order hε_mem hs_pos hs_s₀
    -- 1. qEps ε s ≥ ε^{-1/12} - 1
    have hqE_ge : ε ^ (-(1 / 12 : ℝ)) - 1 ≤ qEps ε s := by
      have h1 : ε / (1 + qEps ε s) ^ 3 ≤ b := by
        have : ε / (1 + qEps ε s) ^ 3 ≤ s := by
          have hnn : 0 ≤ (1 - ε) * Real.exp (-qEps ε s) :=
            mul_nonneg (by linarith [hε_mem.2]) (Real.exp_pos _).le
          unfold gEps at hgq; linarith
        exact this.trans hs.2.le
      have h2 : ε ^ (-(1 / 4 : ℝ)) ≤ (1 + qEps ε s) ^ 3 := by
        have hcb : 0 < (1 + qEps ε s) ^ 3 := by positivity
        rw [div_le_iff₀ hcb] at h1
        have : ε / b = ε ^ (-(1 / 4 : ℝ)) := by
          dsimp [b]
          rw [show ε / ε ^ (5 / 4 : ℝ) = ε ^ (1 : ℝ) * ε ^ (-(5 / 4 : ℝ)) by
            rw [Real.rpow_one, Real.rpow_neg hε0.le, div_eq_mul_inv],
            ← Real.rpow_add hε0]
          norm_num
        rw [← this, div_le_iff₀ hb_pos]; linarith
      have h3 : (ε ^ (-(1 / 12 : ℝ))) ^ 3 = ε ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
      rw [← h3] at h2
      have h4 : ε ^ (-(1 / 12 : ℝ)) ≤ 1 + qEps ε s := by
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      linarith
    -- 2. qLap s ≤ (1/2) ε^{-1/12} - 1
    have hqL_le : qLap s ≤ (1 / 2) * ε ^ (-(1 / 12 : ℝ)) - 1 := by
      have h1 : qLap s ≤ Real.log 2 + (5 / 4) * (-Real.log ε) := by
        unfold qLap
        have := Real.log_le_log (by positivity) hs.1.le
        rw [Real.log_mul (by norm_num) hb_pos.ne', Real.log_rpow hε0] at this
        have hl2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        linarith
      have h2 : -Real.log ε ≤ 24 * ε ^ (-(1 / 24 : ℝ)) := by
        have := log_le_rpow_of_pos (inv_pos.mpr hε0) (by norm_num : (0 : ℝ) < 1 / 24)
        rw [Real.log_inv, Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le] at this
        simpa using this
      have hl2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hsq : (ε ^ (-(1 / 24 : ℝ))) ^ 2 = ε ^ (-(1 / 12 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
      nlinarith
    have hfactor1 : (1 / 2) * ε ^ (-(1 / 12 : ℝ)) ≤ qEps ε s - qLap s := by linarith
    -- 3. qPar s ≥ ε^{-5/12} - 1
    have hqP_ge : ε ^ (-(5 / 12 : ℝ)) - 1 ≤ qPar s := by
      unfold qPar
      have h1 : b ^ (-(1 / 3 : ℝ)) ≤ s ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hs_pos hs.2.le (by norm_num)
      have h2 : b ^ (-(1 / 3 : ℝ)) = ε ^ (-(5 / 12 : ℝ)) := by
        dsimp [b]; rw [← Real.rpow_mul hε0.le]; norm_num
      linarith
    have h512_ge : ε ^ (-(1 / 12 : ℝ)) ≤ ε ^ (-(5 / 12 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε_mem.2.le (by norm_num)
    have hfactor2 : (1 / 2) * ε ^ (-(5 / 12 : ℝ)) ≤ 2 * qPar s - qEps ε s - qLap s := by
      linarith
    have hprod_exp : ε ^ (-(1 / 12 : ℝ)) * ε ^ (-(5 / 12 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hε0]; norm_num
    have hmul : (1 / 4) * ε ^ (-(1 / 2 : ℝ)) ≤
        (qEps ε s - qLap s) * (2 * qPar s - qEps ε s - qLap s) := by
      calc (1 / 4 : ℝ) * ε ^ (-(1 / 2 : ℝ))
          = ((1 / 2) * ε ^ (-(1 / 12 : ℝ))) * ((1 / 2) * ε ^ (-(5 / 12 : ℝ))) := by
              rw [← hprod_exp]; ring
        _ ≤ (qEps ε s - qLap s) * (2 * qPar s - qEps ε s - qLap s) :=
              mul_le_mul hfactor1 hfactor2 (by positivity) (by linarith [show 0 ≤ ε ^ (-(1 / 12 : ℝ)) by positivity])
    have hid : Δ s = -((qEps ε s - qLap s) * (2 * qPar s - qEps ε s - qLap s)) := by
      dsimp [Δ]; ring
    linarith
  have htail : ∫ s in Ioo 0 s₀, Δ s ≤ -(1 / 8 : ℝ) * ε ^ (3 / 4 : ℝ) := by
    have hneg_ge : ∫ s in Ioo 0 s₀, (-Δ s) ≥ ∫ s in Ioo a b, (-Δ s) :=
      setIntegral_mono_set hI1.neg
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => neg_nonneg.mpr (hΔ_nonpos s hs))
        hsub_ab.eventuallyLE
    have hIab : IntegrableOn Δ (Ioo a b) volume := hI1.mono_set hsub_ab
    have hc : IntegrableOn (fun _ : ℝ => (1 / 4 : ℝ) * ε ^ (-(1 / 2 : ℝ))) (Ioo a b) volume := by
      exact integrableOn_const (by simp)
    have hab_ge : (1 / 8 : ℝ) * ε ^ (3 / 4 : ℝ) ≤ ∫ s in Ioo a b, (-Δ s) := by
      calc (1 / 8 : ℝ) * ε ^ (3 / 4 : ℝ)
          = (b - a) * ((1 / 4 : ℝ) * ε ^ (-(1 / 2 : ℝ))) := by
              have hba : b - a = (1 / 2) * ε ^ (5 / 4 : ℝ) := by dsimp [a, b]; ring
              rw [hba, show ((1 / 2 : ℝ) * ε ^ (5 / 4 : ℝ)) * ((1 / 4) * ε ^ (-(1 / 2 : ℝ))) =
                (1 / 8) * (ε ^ (5 / 4 : ℝ) * ε ^ (-(1 / 2 : ℝ))) by ring,
                ← Real.rpow_add hε0]
              norm_num
        _ = ∫ _ in Ioo a b, (1 / 4 : ℝ) * ε ^ (-(1 / 2 : ℝ)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
                ENNReal.toReal_ofReal (by dsimp [a]; linarith)]
        _ ≤ ∫ s in Ioo a b, (-Δ s) :=
              setIntegral_mono_on hc hIab.neg measurableSet_Ioo fun s hs => by linarith [hΔ_ab s hs]
    have h1 : (1 / 8 : ℝ) * ε ^ (3 / 4 : ℝ) ≤ -(∫ s in Ioo 0 s₀, Δ s) := by
      rw [← integral_neg]; exact hab_ge.trans hneg_ge
    linarith
  have htotal : w2Sq muMeas (convexComb rhoMeas muMeas ε) - w2Sq muMeas rhoMeas ≤
      C₀ * ε - (1 / 8) * ε ^ (3 / 4 : ℝ) := by
    rw [hsplit_set, setIntegral_union hdisj measurableSet_Ico hI1 hI2] at hw_le
    linarith
  have hdiv : (C₀ * ε - (1 / 8) * ε ^ (3 / 4 : ℝ)) / ε = C₀ - (1 / 8) * ε ^ (-(1 / 4 : ℝ)) := by
    have : ε ^ (3 / 4 : ℝ) / ε = ε ^ (-(1 / 4 : ℝ)) := by
      rw [show ε ^ (3 / 4 : ℝ) / ε = ε ^ (3 / 4 : ℝ) * ε ^ (-1 : ℝ) by
        rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add hε0]
      norm_num
    rw [sub_div, mul_div_cancel_right₀ C₀ hε0.ne', mul_div_assoc, this]
  rw [← hdiv]
  exact div_le_div_of_nonneg_right htotal hε0.le

end DisproofMo327576

open DisproofMo327576 MeasureTheory Set Filter OMA.S_mo_327576 in
open scoped Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327576.main) := by
  intro hmain
  obtain ⟨φ, _, hvar⟩ := hmain 1 zero_lt_one muMeas rhoMeas mu_pac2_l2.1 rho_pac2_l2.1 rho_pac2_l2.2
  obtain ⟨_, htend⟩ := hvar muMeas mu_pac2_l2.1 mu_pac2_l2.2
  set L := ∫ x, φ x ∂muMeas - ∫ x, φ x ∂rhoMeas
  set C₀ := 8 * (Real.exp 10 + 32) * Real.exp 30
  have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      L - 1 < (w2Sq muMeas (convexComb rhoMeas muMeas ε) - w2Sq muMeas rhoMeas) / ε :=
    htend.eventually (lt_mem_nhds (by linarith))
  have hblow : Tendsto (fun ε : ℝ => ε ^ (-(1 / 4 : ℝ))) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun t : ℝ => t ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    refine (h2.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp [Function.comp]
    rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 8 * (C₀ - L + 2) < ε ^ (-(1 / 4 : ℝ)) :=
    hblow.eventually (eventually_gt_atTop _)
  have hev3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ Real.exp (-2000) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ge_mem_nhds (Real.exp_pos (-2000)))] with ε h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨ε, ⟨h1, h2⟩, h3, h4⟩ := ((hev1.and hev2).and hev3).exists
  have hbd := diff_quot_bound h3 h4
  linarith
