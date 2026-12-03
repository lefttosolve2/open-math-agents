import OMAStatements.S_mo_300228
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_300228

universe u v w

private theorem unitInterval_prob : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by simp [unitIntervalMeasure, StieltjesFunction.measure_Ioc]

private noncomputable def rationalIndicator (q : ℚ × ℚ) : Lp ℝ 2 unitIntervalMeasure :=
  letI := unitInterval_prob
  indicatorConstLp 2 (measurableSet_Ioo (a := (q.1 : ℝ)) (b := (q.2 : ℝ)))
    (measure_ne_top _ _) 1

private theorem counterexample : HilbertCounterexample := by
  let _ : IsProbabilityMeasure unitIntervalMeasure := unitInterval_prob
  refine ⟨fun t ω ↦ t ω, ?_, ?_⟩
  · refine IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun t ↦ (Lp.stronglyMeasurable t).measurable) ?_ (by norm_num) (by norm_num)
    intro s t
    rw [ENNReal.coe_one, one_mul, Lp.edist_def,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [htwo, ← ENNReal.rpow_mul]
    norm_num [edist_eq_enorm_sub, Pi.sub_apply]
  · rintro ⟨Y, hY, hcont⟩
    have hzero : ∀ᵐ ω ∂unitIntervalMeasure, Y 0 ω = 0 :=
      (hY 0).trans (Lp.coeFn_zero ℝ 2 unitIntervalMeasure)
    have hone : ∀ᵐ ω ∂unitIntervalMeasure, ∀ q : ℚ × ℚ,
        ω ∈ Ioo (q.1 : ℝ) (q.2 : ℝ) → Y (rationalIndicator q) ω = 1 := by
      refine ae_all_iff.mpr fun q ↦ ?_
      filter_upwards [hY (rationalIndicator q),
        (indicatorConstLp_coeFn_mem (p := 2) (c := (1 : ℝ))
          (hs := measurableSet_Ioo (a := (q.1 : ℝ)) (b := (q.2 : ℝ)))
          (hμs := measure_ne_top unitIntervalMeasure _))] with ω hy hi hq
      exact hy.trans (hi hq)
    have hagree : ∀ᵐ ω ∂unitIntervalMeasure, Y 0 ω = 0 ∧
        (∀ q : ℚ × ℚ, ω ∈ Ioo (q.1 : ℝ) (q.2 : ℝ) → Y (rationalIndicator q) ω = 1) ∧
        ContinuousAt (fun t ↦ Y t ω) 0 := by
      filter_upwards [hzero, hone, hcont] with ω h₀ h₁ hc
      exact ⟨h₀, h₁, hc⟩
    obtain ⟨ω, hω₀, hω₁, hωc⟩ := hagree.exists
    obtain ⟨ε, hε, hsmall⟩ := Metric.continuousAt_iff.mp hωc 1 zero_lt_one
    have hε₂ : 0 < ε ^ 2 / 2 := by positivity
    obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (sub_lt_self ω hε₂)
    obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (lt_add_of_pos_right ω hε₂)
    have hab : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (ha₂.trans hb₁)
    have hinterval : StieltjesFunction.id.measure (Ioo (a : ℝ) (b : ℝ)) =
        ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
      simp [StieltjesFunction.measure_Ioo, StieltjesFunction.id_leftLim]
    have hvol : unitIntervalMeasure.real (Ioo (a : ℝ) (b : ℝ)) ≤ (b : ℝ) - (a : ℝ) := by
      rw [measureReal_def, unitIntervalMeasure, Measure.restrict_apply measurableSet_Ioo]
      refine (ENNReal.toReal_mono ?_ (measure_mono inter_subset_left)).trans_eq ?_
      · rw [hinterval]
        simp
      · rw [hinterval, ENNReal.toReal_ofReal hab.le]
    have hnorm : ‖rationalIndicator (a, b)‖ < ε := by
      change ‖indicatorConstLp 2 (measurableSet_Ioo (a := (a : ℝ)) (b := (b : ℝ)))
        (measure_ne_top unitIntervalMeasure _) (1 : ℝ)‖ < ε
      rw [norm_indicatorConstLp (by norm_num) (by simp)]
      norm_num only [norm_one, one_mul, ENNReal.toReal_ofNat]
      calc
        _ ≤ ((b : ℝ) - (a : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow measureReal_nonneg hvol (by norm_num)
        _ < (ε ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          apply Real.rpow_lt_rpow hab.le _ (by norm_num)
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          linarith
        _ = ε := by rw [← Real.rpow_mul hε.le]; norm_num
    have hsmall' := hsmall (show dist (rationalIndicator (a, b)) 0 < ε by simpa using hnorm)
    rw [hω₁ (a, b) ⟨ha₂, hb₁⟩, hω₀] at hsmall'
    norm_num [Real.dist_eq] at hsmall'

private theorem dyadic_bracket {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ n : ℕ, d ≤ (1 / 2 : ℝ) ^ n ∧ (1 / 2 : ℝ) ^ n < 2 * d := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < d := (hlim.eventually_lt_const hd).exists
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, pow_zero] at this
    exact (not_lt_of_ge hd₁) this
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hmin := Nat.find_min hex (show n < Nat.find hex by rw [hn]; exact Nat.lt_succ_self n)
  have hspec := Nat.find_spec hex
  rw [hn, pow_succ] at hspec
  exact ⟨n, le_of_not_gt hmin, by linarith⟩

private theorem ae_geometric_envelope {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω}
    (D : ℕ → Ω → ℝ≥0) {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hD : ∀ n, Measurable (D n))
    (hM : (∑' n, ∫⁻ ω, ENNReal.ofReal (((D n ω : ℝ) / r ^ n) ^ p) ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (D n ω : ℝ) ≤ C * r ^ n := by
  let term : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (((D n ω : ℝ) / r ^ n) ^ p)
  have hm : ∀ n, Measurable (term n) := by
    intro n
    exact (((hD n).coe_nnreal_real.div_const _).pow_const p).ennreal_ofReal
  have hsum : ∫⁻ ω, (∑' n, term n ω) ∂P ≠ ∞ := by
    rw [lintegral_tsum (fun n ↦ (hm n).aemeasurable)]
    exact hM
  have hmeas : Measurable fun ω ↦ ∑' n, term n ω := by
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun n _ ↦ hm n
  filter_upwards [ae_lt_top hmeas hsum] with ω hω
  let R : ℝ := (∑' n, term n ω).toReal
  refine ⟨R ^ p⁻¹, Real.rpow_nonneg ENNReal.toReal_nonneg _, fun n ↦ ?_⟩
  have hpart : term n ω ≤ ∑' m, term m ω := ENNReal.le_tsum n
  have hpow : ((D n ω : ℝ) / r ^ n) ^ p ≤ R := by
    have h := ENNReal.toReal_mono hω.ne hpart
    rwa [show (term n ω).toReal = ((D n ω : ℝ) / r ^ n) ^ p from
      ENNReal.toReal_ofReal (by positivity)] at h
  exact (div_le_iff₀ (pow_pos hr n)).mp
    ((Real.le_rpow_inv_iff_of_pos (by positivity) ENNReal.toReal_nonneg hp).mpr hpow)

private theorem dyadic : DyadicCriterion.{u, v, w} := by
  classical
  intro T E Ω _ _ _ _ _ _ _ P _ o X π D p γ hp hγ hXm hXc hπ hDm hD hM
  let r : ℝ := (1 / 2 : ℝ) ^ γ
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hden : 0 < 1 - r := sub_pos.mpr hr₁
  have hπlim (t : T) : Tendsto (fun n ↦ π n t) atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hπ n t)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  let good : Ω → Prop := fun ω ↦ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    (∀ n t, t ∈ Metric.closedBall o (k : ℝ) →
      dist (X (π n t) ω) (X (π (n + 1) t) ω) ≤ C * r ^ n) ∧
    (∀ n s, s ∈ Metric.closedBall o (k : ℝ) →
      ∀ t, t ∈ Metric.closedBall o (k : ℝ) →
      dist s t ≤ (1 / 2 : ℝ) ^ n → dist (X (π n s) ω) (X (π n t) ω) ≤ C * r ^ n)
  have haegood : ∀ᵐ ω ∂P, good ω := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hgeom : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (D k n ω : ℝ) ≤ C * r ^ n :=
      ae_geometric_envelope (D k) hp hr (hDm k) (hM k)
    filter_upwards [ae_all_iff.mpr (hD k), hgeom] with ω hinc hbound
    obtain ⟨C, hC, hCn⟩ := hbound
    exact ⟨C, hC, fun n t ht ↦ ((hinc n).1 t ht).trans (hCn n),
      fun n s hs t ht hst ↦ ((hinc n).2 s hs t ht hst).trans (hCn n)⟩
  obtain ⟨bad, hbad, hbadm, hbad₀⟩ := exists_measurable_superset_of_null (ae_iff.mp haegood)
  have haebad : ∀ᵐ ω ∂P, ω ∉ bad := ae_iff.mpr (by simpa using hbad₀)
  have hgood {ω : Ω} (hω : ω ∉ bad) : good ω := by
    by_contra h
    exact hω (hbad h)
  let e : E := Classical.choice ‹Nonempty E›
  let Z : ℕ → T → Ω → E := fun n t ω ↦ if ω ∈ bad then e else X (π n t) ω
  let Y : T → Ω → E := fun t ω ↦ limUnder atTop (fun n ↦ Z n t ω)
  have hlim (t : T) (ω : Ω) : Tendsto (fun n ↦ Z n t ω) atTop (𝓝 (Y t ω)) := by
    suffices ∃ y : E, Tendsto (fun n ↦ Z n t ω) atTop (𝓝 y) by
      obtain ⟨y, hy⟩ := this
      simpa only [Y, hy.limUnder_eq] using hy
    by_cases hω : ω ∈ bad
    · exact ⟨e, by simp [Z, hω]⟩
    · obtain ⟨k, hk⟩ := exists_nat_gt (dist t o)
      obtain ⟨C, -, hC, -⟩ := hgood hω k
      simpa [Z, hω] using cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric r C hr₁
          (fun n ↦ hC n t (Metric.mem_closedBall.mpr hk.le)))
  have hXlim (t : T) {ω : Ω} (hω : ω ∉ bad) :
      Tendsto (fun n ↦ X (π n t) ω) atTop (𝓝 (Y t ω)) := by
    simpa [Z, hω] using hlim t ω
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro t
    apply measurable_of_tendsto_metrizable
      (f := fun n ↦ Z n t) (fun n ↦ Measurable.ite hbadm measurable_const (hXm _))
    exact tendsto_pi_nhds.mpr (hlim t)
  · intro t
    obtain ⟨u, hu, hXu⟩ := ((hXc t).comp (hπlim t)).exists_seq_tendsto_ae'
    filter_upwards [haebad, hXu] with ω hω hx
    exact tendsto_nhds_unique ((hXlim t hω).comp hu) hx
  · filter_upwards [haebad] with ω hω k
    obtain ⟨C, hC₀, hC, hnear⟩ := hgood hω k
    let A : ℝ := C / (1 - r) + C + C / (1 - r)
    have hquotient : 0 ≤ C / (1 - r) := div_nonneg hC₀ hden.le
    have hA : 0 ≤ A := add_nonneg (add_nonneg hquotient hC₀) hquotient
    refine ⟨⟨A * (2 : ℝ) ^ γ, by positivity⟩, ?_⟩
    intro s hs t ht hst
    by_cases heq : s = t
    · subst t
      simp [Real.zero_rpow hγ.ne']
    have hpos : 0 < dist s t := dist_pos.mpr heq
    obtain ⟨n, hn, hn'⟩ := dyadic_bracket hpos hst
    have hscale : r ^ n ≤ (2 : ℝ) ^ γ * dist s t ^ γ := by
      rw [show r ^ n = ((1 / 2 : ℝ) ^ n) ^ γ by
        change ((1 / 2 : ℝ) ^ γ) ^ n = ((1 / 2 : ℝ) ^ n) ^ γ
        rw [← Real.rpow_mul_natCast (by norm_num), mul_comm γ,
          Real.rpow_natCast_mul (by norm_num)]]
      rw [← Real.mul_rpow (by norm_num) dist_nonneg]
      exact Real.rpow_le_rpow (by positivity) hn'.le hγ.le
    have htail (t : T) (ht : t ∈ Metric.closedBall o (k : ℝ)) :
        dist (X (π n t) ω) (Y t ω) ≤ C * r ^ n / (1 - r) :=
      dist_le_of_le_geometric_of_tendsto r C hr₁ (fun m ↦ hC m t ht) (hXlim t hω) n
    change dist (Y s ω) (Y t ω) ≤ (A * (2 : ℝ) ^ γ) * dist s t ^ γ
    calc
      dist (Y s ω) (Y t ω) ≤ dist (X (π n s) ω) (Y s ω) +
          dist (X (π n s) ω) (X (π n t) ω) + dist (X (π n t) ω) (Y t ω) := by
        have h₁ := dist_triangle (Y s ω) (X (π n s) ω) (Y t ω)
        have h₂ := dist_triangle (X (π n s) ω) (X (π n t) ω) (Y t ω)
        rw [dist_comm (Y s ω) (X (π n s) ω)] at h₁
        linarith
      _ ≤ C * r ^ n / (1 - r) + C * r ^ n + C * r ^ n / (1 - r) :=
        add_le_add (add_le_add (htail s hs) (hnear n s hs t ht hn)) (htail t ht)
      _ = A * r ^ n := by dsimp [A]; ring
      _ ≤ (A * (2 : ℝ) ^ γ) * dist s t ^ γ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hscale hA

end OMA.S_mo_300228

theorem OMA.solution : type_of% @OMA.S_mo_300228.main :=
  ⟨OMA.S_mo_300228.counterexample, OMA.S_mo_300228.dyadic⟩
