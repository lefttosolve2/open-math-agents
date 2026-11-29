import OMAStatements.S_mo_228521

-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory Filter Topology

namespace OMA.S_mo_228521_Disproof

private noncomputable def p (ε x : ℝ) : ℝ :=
  (Set.Ioo (0 : ℝ) ε).indicator (fun _ => (2 * ε)⁻¹) x -
  (Set.Ioo ε (2 * ε)).indicator (fun _ => (2 * ε)⁻¹) x

private lemma integrable_indicator_Ioo_const (a b c : ℝ) :
    Integrable ((Set.Ioo a b).indicator (fun _ => c)) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp [Real.volume_Ioo]))

private lemma hp_int (ε : ℝ) (_ : 0 < ε) : Integrable (p ε) :=
  (integrable_indicator_Ioo_const 0 ε (2 * ε)⁻¹).sub
    (integrable_indicator_Ioo_const ε (2 * ε) (2 * ε)⁻¹)

private lemma integral_Ioo_const (a b c : ℝ) (hab : a ≤ b) :
    ∫ _ in Set.Ioo a b, c = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma hp_l1 (ε : ℝ) (hε : 0 < ε) : ∫ x, |p ε x| ≤ 1 := by
  have habs : (fun x => |p ε x|) =
      fun x => (Set.Ioo (0 : ℝ) ε).indicator (fun _ => (2 * ε)⁻¹) x +
        (Set.Ioo ε (2 * ε)).indicator (fun _ => (2 * ε)⁻¹) x := by
    ext x
    simp only [p]
    by_cases h1 : x ∈ Set.Ioo (0 : ℝ) ε <;> by_cases h2 : x ∈ Set.Ioo ε (2 * ε)
    · exfalso; linarith [h1.2, h2.1]
    · simp [h1, h2, hε.le]
    · simp [h1, h2, hε.le]
    · simp [h1, h2]
  rw [habs, integral_add (integrable_indicator_Ioo_const 0 ε (2 * ε)⁻¹)
    (integrable_indicator_Ioo_const ε (2 * ε) (2 * ε)⁻¹),
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    integral_Ioo_const 0 ε _ (by linarith), integral_Ioo_const ε (2 * ε) _ (by linarith)]
  have hval : (ε - 0) * (2 * ε)⁻¹ + (2 * ε - ε) * (2 * ε)⁻¹ = 1 := by
    field_simp
    ring
  linarith

private lemma hp_dist : OMA.S_mo_228521.TendsToZeroInDistributions p := by
  intro ψ hψ_smooth _
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := 0)) (η / 2) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 2)] with ε hε
  obtain ⟨hε0, hεδ⟩ := hε
  have hint1 : IntegrableOn ψ (Set.Ioo (0 : ℝ) ε) :=
    hψ_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint2 : IntegrableOn ψ (Set.Ioo ε (2 * ε)) :=
    hψ_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hc1 : IntegrableOn (fun _ : ℝ => ψ 0) (Set.Ioo (0 : ℝ) ε) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hc2 : IntegrableOn (fun _ : ℝ => ψ 0) (Set.Ioo ε (2 * ε)) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hmul : (fun x => p ε x * ψ x) =
      fun x => (Set.Ioo (0 : ℝ) ε).indicator (fun y => (2 * ε)⁻¹ * ψ y) x -
        (Set.Ioo ε (2 * ε)).indicator (fun y => (2 * ε)⁻¹ * ψ y) x := by
    ext x
    simp only [p]
    by_cases h1 : x ∈ Set.Ioo (0 : ℝ) ε <;> by_cases h2 : x ∈ Set.Ioo ε (2 * ε) <;>
      simp [h1, h2]
  have heq : ∫ x, p ε x * ψ x =
      (2 * ε)⁻¹ * ((∫ x in Set.Ioo (0 : ℝ) ε, (ψ x - ψ 0)) -
        (∫ x in Set.Ioo ε (2 * ε), (ψ x - ψ 0))) := by
    rw [hmul, integral_sub ((integrable_indicator_iff measurableSet_Ioo).mpr (hint1.const_mul _))
      ((integrable_indicator_iff measurableSet_Ioo).mpr (hint2.const_mul _)),
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      integral_const_mul, integral_const_mul,
      integral_sub hint1 hc1, integral_sub hint2 hc2,
      integral_Ioo_const 0 ε (ψ 0) (by linarith),
      integral_Ioo_const ε (2 * ε) (ψ 0) (by linarith)]
    ring
  have hb1 : ‖∫ x in Set.Ioo (0 : ℝ) ε, (ψ x - ψ 0)‖ ≤ (η / 2) * (volume (Set.Ioo (0 : ℝ) ε)).toReal := by
    apply norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ioo])
    intro x hx
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      linarith [hx.2]
    have h := hδ_spec hdist
    rw [Real.dist_eq] at h
    exact le_of_lt h
  have hb2 : ‖∫ x in Set.Ioo ε (2 * ε), (ψ x - ψ 0)‖ ≤ (η / 2) * (volume (Set.Ioo ε (2 * ε))).toReal := by
    apply norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ioo])
    intro x hx
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hx.1])]
      linarith [hx.2]
    have h := hδ_spec hdist
    rw [Real.dist_eq] at h
    exact le_of_lt h
  have hv1 : (volume (Set.Ioo (0 : ℝ) ε)).toReal = ε := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have hv2 : (volume (Set.Ioo ε (2 * ε))).toReal = ε := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hv1] at hb1
  rw [hv2] at hb2
  rw [Real.dist_eq, sub_zero, heq, abs_mul, abs_of_pos (by positivity : 0 < (2 * ε)⁻¹)]
  have htri : |(∫ x in Set.Ioo (0 : ℝ) ε, (ψ x - ψ 0)) -
      (∫ x in Set.Ioo ε (2 * ε), (ψ x - ψ 0))| ≤ (η / 2) * ε + (η / 2) * ε := by
    calc |(∫ x in Set.Ioo (0 : ℝ) ε, (ψ x - ψ 0)) -
          (∫ x in Set.Ioo ε (2 * ε), (ψ x - ψ 0))|
        ≤ |∫ x in Set.Ioo (0 : ℝ) ε, (ψ x - ψ 0)| +
          |∫ x in Set.Ioo ε (2 * ε), (ψ x - ψ 0)| := abs_sub _ _
      _ ≤ (η / 2) * ε + (η / 2) * ε := add_le_add hb1 hb2
  have hbound : (2 * ε)⁻¹ * ((η / 2) * ε + (η / 2) * ε) = η / 2 := by
    field_simp
    ring
  calc (2 * ε)⁻¹ * |(∫ x in Set.Ioo (0 : ℝ) ε, (ψ x - ψ 0)) -
        (∫ x in Set.Ioo ε (2 * ε), (ψ x - ψ 0))|
      ≤ (2 * ε)⁻¹ * ((η / 2) * ε + (η / 2) * ε) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = η / 2 := hbound
    _ < η := by linarith

end OMA.S_mo_228521_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228521.main) := by
  intro hmain
  have hres := hmain OMA.S_mo_228521_Disproof.p
    OMA.S_mo_228521_Disproof.hp_int
    OMA.S_mo_228521_Disproof.hp_l1
    OMA.S_mo_228521_Disproof.hp_dist
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hlim : Tendsto (fun ε => ∫ x, (ε * OMA.S_mo_228521_Disproof.p ε (ε * x)) * b x)
      (𝓝[>] 0) (𝓝 0) :=
    hres b b.contDiff b.hasCompactSupport
  have hconst : ∀ ε : ℝ, 0 < ε →
      ∫ x, (ε * OMA.S_mo_228521_Disproof.p ε (ε * x)) * b x = (2 : ℝ)⁻¹ * ∫ x, b x := by
    intro ε hε
    have hfun : (fun x => (ε * OMA.S_mo_228521_Disproof.p ε (ε * x)) * b x) =
        fun x => (2 : ℝ)⁻¹ * b x := by
      ext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · have h1 : ε * x ∈ Set.Ioo (0 : ℝ) ε := ⟨mul_pos hε hx.1, by nlinarith [hx.2]⟩
        have h2 : ε * x ∉ Set.Ioo ε (2 * ε) := fun h => by linarith [h.1, h1.2]
        simp only [OMA.S_mo_228521_Disproof.p, Set.indicator_of_mem h1,
          Set.indicator_of_notMem h2, sub_zero]
        have : ε * (2 * ε)⁻¹ = (2 : ℝ)⁻¹ := by field_simp
        rw [this]
      · have hb0 : b x = 0 := by
          by_contra hne
          have hmem : x ∈ Function.support b := hne
          rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
          apply hx
          constructor <;> linarith [(abs_lt.mp hmem).1, (abs_lt.mp hmem).2]
        simp [hb0]
    rw [hfun, integral_const_mul]
  have hb_int : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hlow : (1 / 4 : ℝ) ≤ (2 : ℝ)⁻¹ * ∫ x, b x := by
    have h1 : (1 / 2 : ℝ) ≤ ∫ x in Set.Icc (1 / 4 : ℝ) (3 / 4), b x := by
      have heq_on : Set.EqOn (fun _ : ℝ => (1 : ℝ)) b (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
        intro x hx
        symm
        apply b.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq]
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      rw [← setIntegral_congr_fun measurableSet_Icc heq_on, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have h2 : ∫ x in Set.Icc (1 / 4 : ℝ) (3 / 4), b x ≤ ∫ x, b x :=
      setIntegral_le_integral hb_int (Eventually.of_forall fun x => b.nonneg)
    linarith
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ x, (ε * OMA.S_mo_228521_Disproof.p ε (ε * x)) * b x < 1 / 4 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
  obtain ⟨ε, hlt, hpos⟩ := (hev1.and hev2).exists
  rw [hconst ε hpos] at hlt
  linarith
