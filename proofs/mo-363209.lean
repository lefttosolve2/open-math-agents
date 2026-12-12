import OMAStatements.S_mo_363209

open OMA.S_mo_363209
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.P_mo_363209

abbrev Path := {f : unitInterval → ℝ // Continuous f}

noncomputable def integrand (σ : ℝ) (p : Path × ℝ) (t : unitInterval) : ℝ :=
  Real.exp (σ * p.1.val t + t.val * Real.log p.2)

theorem measurable_integrand (σ : ℝ) :
    Measurable (fun q : (Path × ℝ) × unitInterval ↦ integrand σ q.1 q.2) := by
  have he : Measurable (fun q : unitInterval × Path ↦ q.2.val q.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun f : Path ↦ f.property)
      (fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe)
  have he' : Measurable (fun q : (Path × ℝ) × unitInterval ↦ q.1.1.val q.2) :=
    he.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  unfold integrand
  fun_prop

theorem continuous_integrand (σ : ℝ) (p : Path × ℝ) :
    Continuous (integrand σ p) := by
  have := p.1.property
  unfold integrand
  fun_prop

noncomputable def payoff (σ r : ℝ) (p : Path × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ t, integrand σ p t) ^ r)

theorem measurable_payoff (σ r : ℝ) : Measurable (payoff σ r) := by
  have hi : Measurable (fun p : Path × ℝ ↦ ∫ t, integrand σ p t) :=
    (measurable_integrand σ).stronglyMeasurable.integral_prod_right'.measurable
  unfold payoff
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}

def bridge (B : ℝ≥0 → Ω → ℝ) (t : unitInterval) (ω : Ω) : ℝ :=
  B (time t) ω - t.val * B 1 ω

theorem gaussian (hB : IsBrownianReal B P) :
    IsGaussianProcess (Sum.elim (bridge B) (fun _ : Unit ↦ B 1)) P := by
  classical
  apply hB.isGaussianProcess.of_isGaussianProcess
  rintro (t | u)
  · exact ⟨{time t, 1},
      { toFun x := x ⟨time t, by simp⟩ - t.val * x ⟨1, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, by simp [bridge]⟩
  · exact ⟨{1},
      { toFun x := x ⟨1, by simp⟩
        map_add' x y := by simp
        map_smul' c x := by simp }, by simp⟩

theorem bridge_cov (hB : IsBrownianReal B P) (t : unitInterval) :
    cov[bridge B t, B 1; P] = 0 := by
  have ht : time t ≤ 1 := t.property.2
  have hL s := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  unfold bridge
  rw [covariance_fun_sub_left (hL _) ((hL 1).const_mul _) (hL 1),
    covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval, min_eq_left ht]
  rw [min_self, NNReal.coe_one, mul_one]
  exact sub_self _

theorem bridge_bound (hB : IsBrownianReal B P) (t : unitInterval) (a d : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * bridge B t ω + t.val * d)) ∂P) ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2 + |d|)) := by
  have hg : HasGaussianLaw (bridge B t) P := (gaussian hB).hasGaussianLaw_eval (.inl t)
  have hL s := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht : time t ≤ 1 := t.property.2
  have hmean : ∫ ω, bridge B t ω ∂P = 0 := by
    unfold bridge
    rw [integral_sub (hB.integrable_eval _) ((hB.integrable_eval 1).const_mul _),
      integral_const_mul, hB.integral_eval, hB.integral_eval, mul_zero, sub_zero]
  have hv : Var[bridge B t; P] ≤ 1 := by
    rw [← covariance_self hg.aemeasurable]
    have he : bridge B t = fun ω ↦ B (time t) ω - t.val * B 1 ω := rfl
    change cov[bridge B t, fun ω ↦ B (time t) ω - t.val * B 1 ω; P] ≤ 1
    rw [covariance_fun_sub_right hg.memLp_two (hL _) ((hL 1).const_mul _),
      covariance_const_mul_right, bridge_cov hB t, mul_zero, sub_zero]
    rw [he, covariance_fun_sub_left (hL _) ((hL 1).const_mul _) (hL _),
      covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval,
      min_self, min_eq_right ht]
    change t.val - t.val * t.val ≤ 1
    nlinarith [t.property.2, sq_nonneg t.val]
  have hm := mgf_gaussianReal hg.map_eq_gaussianReal a
  have hi : Integrable (fun ω ↦ Real.exp (a * bridge B t ω)) P := by
    rw [← mgf_pos_iff, hm]
    exact Real.exp_pos _
  have hj : Integrable (fun ω ↦ Real.exp (a * bridge B t ω + t.val * d)) P := by
    simpa only [Real.exp_add] using hi.mul_const (Real.exp (t.val * d))
  rw [← ofReal_integral_eq_lintegral_ofReal hj (Filter.Eventually.of_forall (fun _ ↦ (Real.exp_pos _).le))]
  apply ENNReal.ofReal_le_ofReal
  rw [show (fun ω ↦ Real.exp (a * bridge B t ω + t.val * d)) =
    (fun ω ↦ Real.exp (a * bridge B t ω) * Real.exp (t.val * d)) from
    funext (fun _ ↦ Real.exp_add _ _), integral_mul_const]
  change mgf (bridge B t) P a * Real.exp (t.val * d) ≤ _
  rw [hm, hmean, zero_mul, zero_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hvar : (↑(Var[bridge B t; P].toNNReal) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
    exact hv
  have hd : t.val * d ≤ |d| :=
    (mul_le_mul_of_nonneg_left (le_abs_self d) t.property.1).trans
      (mul_le_of_le_one_left (abs_nonneg d) t.property.2)
  linarith [mul_le_mul_of_nonneg_right hvar (sq_nonneg a)]

end OMA.P_mo_363209

open OMA.P_mo_363209

theorem OMA.solution : type_of% @OMA.S_mo_363209.main := by
  intro Ω _ P _ B hB hm hc σ β hs hb hb'
  let r := 1 / (1 - β)
  have hr : 1 ≤ r := (le_div_iff₀ (sub_pos.mpr hb')).mpr (by linarith)
  let X : Ω → Path := fun ω ↦ ⟨fun t ↦ bridge B t ω, by
    have ht : Continuous time := continuous_subtype_val.subtype_mk _
    exact ((hc ω).comp ht).sub (continuous_subtype_val.mul continuous_const)⟩
  let Z := endpoint B σ
  have mX : Measurable X := (measurable_pi_lambda _ (fun t ↦ by unfold bridge; fun_prop)).subtype_mk
  have mZ : Measurable Z := by unfold Z endpoint; fun_prop
  have hi : IndepFun X Z P := by
    have h := (gaussian hB).indepFun_of_covariance_eq_zero
      (fun t ↦ (by unfold bridge; fun_prop : Measurable (bridge B t)).aemeasurable)
      (fun _ ↦ (hm 1).aemeasurable) (fun t _ ↦ bridge_cov hB t)
    have h' : IndepFun (fun ω t ↦ bridge B t ω) Z P :=
      h.comp measurable_id (show Measurable (fun g : Unit → ℝ ↦ Real.exp (σ * g ())) by fun_prop)
    rw [IndepFun_iff] at h' ⊢
    intro s t hs ht
    apply h' s t _ ht
    change MeasurableSet[((MeasurableSpace.pi).comap
      (Subtype.val : Path → unitInterval → ℝ)).comap X] s at hs
    rw [MeasurableSpace.comap_comp] at hs
    exact hs
  have hF (z : ℝ) : formula P B σ β z = ∫⁻ ω, payoff σ r (X ω, z) ∂P := rfl
  have hM : Measurable (payoff σ r) := measurable_payoff _ _
  refine ⟨?_, ?_, ?_⟩
  · intro z _
    rw [hF]
    let g : Ω × unitInterval → ℝ≥0∞ :=
      fun q ↦ ENNReal.ofReal (integrand σ (X q.1, z) q.2 ^ r)
    have mg : Measurable g := by
      have h := (measurable_integrand σ).comp
        (((mX.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd :
          Measurable (fun q : Ω × unitInterval ↦ ((X q.1, z), q.2)))
      unfold g
      exact (h.pow_const r).ennreal_ofReal
    calc
      _ ≤ ∫⁻ ω, (∫⁻ t, g (ω, t)) ∂P := by
        apply lintegral_mono
        intro ω
        have hc' := continuous_integrand σ (X ω, z)
        have hp : Continuous (fun t ↦ integrand σ (X ω, z) t ^ r) :=
          hc'.rpow_const fun _ ↦ Or.inr (by linarith)
        have ip : Integrable (fun t ↦ integrand σ (X ω, z) t ^ r) volume :=
          hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have ic : Integrable (integrand σ (X ω, z)) volume :=
          hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        change payoff σ r (X ω, z) ≤
          ∫⁻ t, ENNReal.ofReal (integrand σ (X ω, z) t ^ r)
        rw [← ofReal_integral_eq_lintegral_ofReal ip
          (Filter.Eventually.of_forall (fun _ ↦ Real.rpow_nonneg (Real.exp_pos _).le _))]
        unfold payoff
        apply ENNReal.ofReal_le_ofReal
        have hpow : Continuous (fun x : ℝ ↦ x ^ r) :=
          continuous_id.rpow_const (fun _ ↦ Or.inr (zero_le_one.trans hr))
        exact (convexOn_rpow hr).map_integral_le hpow.continuousOn isClosed_Ici
          (Filter.Eventually.of_forall (fun _ ↦ (Real.exp_pos _).le))
          ic ip
      _ = ∫⁻ t, ∫⁻ ω, g (ω, t) ∂P :=
        lintegral_lintegral_swap (f := fun ω t ↦ g (ω, t)) mg.aemeasurable
      _ ≤ ∫⁻ _ : unitInterval, ENNReal.ofReal (Real.exp ((r * σ) ^ 2 / 2 + |r * Real.log z|)) := by
        apply lintegral_mono
        intro t
        convert bridge_bound hB t (r * σ) (r * Real.log z) using 1
        apply lintegral_congr
        intro ω
        simp only [g, integrand, X, ← Real.exp_mul]
        congr 2
        ring
      _ < ∞ := lintegral_const_lt_top ENNReal.ofReal_ne_top
  · rw [funext hF]
    exact (hM.comp ((mX.comp measurable_snd).prodMk measurable_fst :
      Measurable (fun q : ℝ × Ω ↦ (X q.2, q.1)))).lintegral_prod_right'
  · intro s hs'
    have mXZ := mX.prodMk mZ
    have hpre : (fun ω ↦ (X ω, Z ω)) ⁻¹' (Set.univ ×ˢ s) = Z ⁻¹' s := by ext; simp
    have hpay : ∀ ω, payoff σ r (X ω, Z ω) = OMA.S_mo_363209.moment B σ β ω := by
      intro ω
      unfold payoff OMA.S_mo_363209.moment
      congr 2
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t ↦ by
        simp only [integrand, X, Z, endpoint, Real.log_exp, bridge]
        congr 1
        ring)
    simp_rw [← hpay]
    rw [← hpre, ← lintegral_map hM mXZ, ← Measure.restrict_map mXZ (MeasurableSet.univ.prod hs'),
      hi.map_prod_eq_prod_map_map mX.aemeasurable mZ.aemeasurable,
      setLIntegral_prod_symm _ hM.aemeasurable]
    apply setLIntegral_congr_fun hs'
    intro z _
    rw [hF, Measure.restrict_univ]
    exact lintegral_map (f := fun x : Path ↦ payoff σ r (x, z))
      (hM.comp (measurable_id.prodMk measurable_const)) mX
