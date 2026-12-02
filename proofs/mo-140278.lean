import OMAStatements.S_mo_140278

namespace OMA.P_mo_140278

open MeasureTheory ProbabilityTheory Complex Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

private lemma q17 (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm, abs_sub_comm a b, add_comm (Real.exp a)]
    exact this b a (le_of_not_ge hab)
  have h1 : Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := by
    have hle : a - b + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp (a - b)
    have hmul : Real.exp b * (1 - Real.exp (a - b)) ≤ Real.exp b * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos b).le
    have q114 : Real.exp b * (1 - Real.exp (a - b)) = Real.exp b - Real.exp a := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    linarith [q114]
  have h0 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  calc Real.exp b - Real.exp a
      ≤ (b - a) * Real.exp b := h1
    _ ≤ (b - a) * (Real.exp a + Real.exp b) := by
        gcongr
        linarith [Real.exp_pos a]

private lemma q1 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] (ν : Measure W) [IsGaussian ν]
    (g : StrongDual ℝ W) (t : ℝ) :
    Integrable (fun x => Real.exp (t * g x)) ν := by
  have q111 : ν.map g = gaussianReal (ν[g]) (Var[g; ν]).toNNReal :=
    IsGaussian.map_eq_gaussianReal g
  have q112 : Integrable (fun y : ℝ => Real.exp (t * y)) (ν.map g) := by
    rw [q111]
    exact integrable_exp_mul_gaussianReal t
  exact (integrable_map_measure (by fun_prop) g.continuous.aemeasurable).mp q112

private lemma q3 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (q8 : (∫ x, x ∂ν) = 0) (g : StrongDual ℝ W) :
    ν[g] = 0 := by
  rw [IsGaussian.integral_dual g, q8, map_zero]

private lemma q2 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (q8 : (∫ x, x ∂ν) = 0) (g : StrongDual ℝ W) :
    Var[g; ν] = ∫ x, (g x) ^ 2 ∂ν := by
  rw [variance_eq_integral g.continuous.aemeasurable, q3 ν q8 g]
  simp

private lemma q19 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (q8 : (∫ x, x ∂ν) = 0) (g : StrongDual ℝ W) (t : ℝ) :
    ∫ x, Real.exp (t * g x) ∂ν = Real.exp ((∫ x, (g x) ^ 2 ∂ν) * t ^ 2 / 2) := by
  have q94 := mgf_gaussianReal (IsGaussian.map_eq_gaussianReal (μ := ν) g) t
  rw [q3 ν q8 g, q2 ν q8 g] at q94
  have hnn : (∫ x, (g x) ^ 2 ∂ν).toNNReal = ∫ x, (g x) ^ 2 ∂ν :=
    Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)
  simpa [mgf, hnn, mul_comm t] using q94

private lemma q7 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (q8 : (∫ x, x ∂ν) = 0)
    (g₁ g₂ : StrongDual ℝ W) :
    ∫ x, cexp ((g₁ x : ℂ) + I * (g₂ x : ℂ)) ∂ν =
      cexp (((∫ x, (g₁ x) ^ 2 ∂ν : ℝ) : ℂ) / 2 + I * ((∫ x, g₁ x * g₂ x ∂ν : ℝ) : ℂ) -
        ((∫ x, (g₂ x) ^ 2 ∂ν : ℝ) : ℂ) / 2) := by
  let w₁ : W → ℝ := fun x => 1 + Real.cos (g₂ x)
  let w₂ : W → ℝ := fun x => 1 + Real.sin (g₂ x)
  have hw₁_nonneg : ∀ x, 0 ≤ w₁ x := fun x => by linarith [Real.neg_one_le_cos (g₂ x)]
  have hw₁_le : ∀ x, w₁ x ≤ 2 := fun x => by linarith [Real.cos_le_one (g₂ x)]
  have hw₂_nonneg : ∀ x, 0 ≤ w₂ x := fun x => by linarith [Real.neg_one_le_sin (g₂ x)]
  have hw₂_le : ∀ x, w₂ x ≤ 2 := fun x => by linarith [Real.sin_le_one (g₂ x)]
  let μ₁ : Measure W := ν.withDensity (fun x => ENNReal.ofReal (w₁ x))
  let μ₂ : Measure W := ν.withDensity (fun x => ENNReal.ofReal (w₂ x))
  have q21 : ∀ (w : W → ℝ), Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 2) →
      ∀ t : ℝ, Integrable (fun x => Real.exp (t * g₁ x)) (ν.withDensity (fun x => ENNReal.ofReal (w x))) := by
    intro w q58 hw0 hw2 t
    refine (integrable_withDensity_iff_integrable_smul₀
      q58.real_toNNReal.aemeasurable).mpr ?_
    refine ((q1 ν g₁ t).const_mul 2).mono' ?_ ?_
    · exact ((q58.real_toNNReal.coe_nnreal_real).mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards with x
      have hx0 : (0 : ℝ) ≤ (Real.toNNReal (w x) : ℝ) := NNReal.coe_nonneg _
      rw [NNReal.smul_def, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hx0 (Real.exp_pos _).le)]
      rw [Real.coe_toNNReal _ (hw0 x)]
      gcongr
      exact hw2 x
  have hexpSet_ν : integrableExpSet g₁ ν = Set.univ := by
    ext t
    simpa [integrableExpSet] using q1 ν g₁ t
  have hexpSet_μ₁ : integrableExpSet g₁ μ₁ = Set.univ := by
    ext t
    simpa [integrableExpSet] using q21 w₁ (by fun_prop) hw₁_nonneg hw₁_le t
  have hexpSet_μ₂ : integrableExpSet g₁ μ₂ = Set.univ := by
    ext t
    simpa [integrableExpSet] using q21 w₂ (by fun_prop) hw₂_nonneg hw₂_le t
  let F : ℂ → ℂ := fun z =>
    (complexMGF g₁ μ₁ z - complexMGF g₁ ν z) + I * (complexMGF g₁ μ₂ z - complexMGF g₁ ν z)
  let G : ℂ → ℂ := fun z =>
    cexp (z ^ 2 * ((∫ x, (g₁ x) ^ 2 ∂ν : ℝ) : ℂ) / 2 +
      I * z * ((∫ x, g₁ x * g₂ x ∂ν : ℝ) : ℂ) -
      ((∫ x, (g₂ x) ^ 2 ∂ν : ℝ) : ℂ) / 2)
  have q107 : AnalyticOnNhd ℂ F Set.univ := by
    have h0 : AnalyticOnNhd ℂ (complexMGF g₁ ν) Set.univ := by
      simpa [hexpSet_ν] using (analyticOnNhd_complexMGF (X := g₁) (μ := ν))
    have h1 : AnalyticOnNhd ℂ (complexMGF g₁ μ₁) Set.univ := by
      simpa [hexpSet_μ₁] using (analyticOnNhd_complexMGF (X := g₁) (μ := μ₁))
    have h2 : AnalyticOnNhd ℂ (complexMGF g₁ μ₂) Set.univ := by
      simpa [hexpSet_μ₂] using (analyticOnNhd_complexMGF (X := g₁) (μ := μ₂))
    exact (h1.sub h0).add (analyticOnNhd_const.mul (h2.sub h0))
  have q106 : AnalyticOnNhd ℂ G Set.univ := by
    refine AnalyticOnNhd.cexp ?_
    refine ((((analyticOnNhd_id.pow 2).mul analyticOnNhd_const).div
      analyticOnNhd_const (fun _ _ => by norm_num)).add
      ((analyticOnNhd_const.mul analyticOnNhd_id).mul analyticOnNhd_const)).sub
      (analyticOnNhd_const.div analyticOnNhd_const (fun _ _ => by norm_num))
  have q72 : ∀ z : ℂ, F z = ∫ x, cexp (z * (g₁ x : ℂ) + I * (g₂ x : ℂ)) ∂ν := by
    intro z
    have q10 : Integrable (fun x => cexp (z * (g₁ x : ℂ))) ν := by
      refine (q1 ν g₁ z.re).mono' (by fun_prop) ?_
      filter_upwards with x
      rw [Complex.norm_exp]
      simp [mul_re]
    have q11 : ∀ (w : W → ℝ), Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 2) →
        Integrable (fun x => (w x : ℂ) * cexp (z * (g₁ x : ℂ))) ν := by
      intro w q58 hw0 hw2
      refine (q10.norm.const_mul 2).mono' ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp q58).aestronglyMeasurable.mul
          q10.aestronglyMeasurable
      · filter_upwards with x
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
        gcongr
        exact hw2 x
    have hc1 : complexMGF g₁ μ₁ z = ∫ x, (w₁ x : ℂ) * cexp (z * (g₁ x : ℂ)) ∂ν := by
      simp only [complexMGF, μ₁]
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw₁_nonneg x), Complex.real_smul]
    have hc2 : complexMGF g₁ μ₂ z = ∫ x, (w₂ x : ℂ) * cexp (z * (g₁ x : ℂ)) ∂ν := by
      simp only [complexMGF, μ₂]
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw₂_nonneg x), Complex.real_smul]
    have q89 : complexMGF g₁ μ₁ z - complexMGF g₁ ν z =
        ∫ x, (Real.cos (g₂ x) : ℂ) * cexp (z * (g₁ x : ℂ)) ∂ν := by
      rw [hc1, complexMGF, ← integral_sub (q11 w₁ (by fun_prop) hw₁_nonneg hw₁_le) q10]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [w₁, add_mul]
    have q88 : complexMGF g₁ μ₂ z - complexMGF g₁ ν z =
        ∫ x, (Real.sin (g₂ x) : ℂ) * cexp (z * (g₁ x : ℂ)) ∂ν := by
      rw [hc2, complexMGF, ← integral_sub (q11 w₂ (by fun_prop) hw₂_nonneg hw₂_le) q10]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [w₂, add_mul]
    have q78 : Integrable (fun x => (Real.cos (g₂ x) : ℂ) * cexp (z * (g₁ x : ℂ))) ν := by
      refine ((q11 w₁ (by fun_prop) hw₁_nonneg hw₁_le).sub q10).congr ?_
      filter_upwards with x; simp [w₁, add_mul]
    have q76 : Integrable (fun x => I * ((Real.sin (g₂ x) : ℂ) * cexp (z * (g₁ x : ℂ)))) ν := by
      refine (((q11 w₂ (by fun_prop) hw₂_nonneg hw₂_le).sub q10).const_mul I).congr ?_
      filter_upwards with x; simp [w₂, add_mul]
    dsimp only [F]
    rw [q89, q88, ← integral_const_mul, ← integral_add q78 q76]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Complex.exp_add, mul_comm I (g₂ x : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have q57 : ∀ t : ℝ, F ((t : ℂ) * I) = G ((t : ℂ) * I) := by
    intro t
    rw [q72]
    let L : StrongDual ℝ W := t • g₁ + g₂
    have hL : ∫ x, cexp ((t : ℂ) * I * (g₁ x : ℂ) + I * (g₂ x : ℂ)) ∂ν =
        charFunDual ν L := by
      simp only [charFunDual_apply]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [L, add_apply, smul_apply, smul_eq_mul,
        ofReal_add, ofReal_mul]
      ring
    rw [hL, IsGaussian.charFunDual_eq, integral_complex_ofReal,
      q3 ν q8 L, q2 ν q8 L]
    have q123 : ∫ x, (L x) ^ 2 ∂ν =
        t ^ 2 * ∫ x, (g₁ x) ^ 2 ∂ν + 2 * t * ∫ x, g₁ x * g₂ x ∂ν + ∫ x, (g₂ x) ^ 2 ∂ν := by
      have q98 : MemLp (fun x => (g₁ x) ^ 2) 1 ν := by
        simpa [memLp_one_iff_integrable] using (IsGaussian.memLp_dual ν g₁ 2 (by simp)).integrable_sq
      have q97 : MemLp (fun x => (g₂ x) ^ 2) 1 ν := by
        simpa [memLp_one_iff_integrable] using (IsGaussian.memLp_dual ν g₂ 2 (by simp)).integrable_sq
      have q113 : Integrable (fun x => g₁ x * g₂ x) ν :=
        (IsGaussian.memLp_dual ν g₁ 2 (by simp)).integrable_mul
          (IsGaussian.memLp_dual ν g₂ 2 (by simp))
      have q120 : (fun x => (L x) ^ 2) = fun x =>
          t ^ 2 * (g₁ x) ^ 2 + (2 * t * (g₁ x * g₂ x) + (g₂ x) ^ 2) := by
        ext x
        simp only [L, add_apply, smul_apply, smul_eq_mul]
        ring
      have i1 : Integrable (fun x => t ^ 2 * (g₁ x) ^ 2) ν := (q98.integrable le_rfl).const_mul _
      have i2 : Integrable (fun x => 2 * t * (g₁ x * g₂ x)) ν := q113.const_mul _
      have i3 : Integrable (fun x => (g₂ x) ^ 2) ν := q97.integrable le_rfl
      have i23 : Integrable (fun x => 2 * t * (g₁ x * g₂ x) + (g₂ x) ^ 2) ν := i2.add i3
      rw [q120, integral_add i1 i23, integral_add i2 i3,
        integral_const_mul, integral_const_mul]
      ring
    dsimp only [G]
    rw [q123]
    push_cast
    simp only [zero_mul, zero_sub]
    congr 1
    rw [show ((t : ℂ) * I) ^ 2 = (t : ℂ) ^ 2 * I ^ 2 by ring,
      show I * ((t : ℂ) * I) = (t : ℂ) * I ^ 2 by ring, I_sq]
    ring
  have q84 : F = G := by
    ext z
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq q107 q106
      isPreconnected_univ (z₀ := (0 : ℂ)) (Set.mem_univ 0) ?_ (Set.mem_univ z)
    rw [frequently_iff_seq_forall]
    refine ⟨fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I, ?_, fun n => q57 _⟩
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have ht : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hct := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const I
      simpa using hct
    · exact Set.mem_compl_singleton_iff.mpr
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero)
  have h1 : F 1 = G 1 := congrFun q84 1
  rw [q72 1] at h1
  simpa [G] using h1

private lemma q4 {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] :
    (⋂ L ∈ {L : Submodule ℝ W | MeasurableSet (L : Set W) ∧ ν (L : Set W) = 1},
        (L : Set W)) ⊆
      {h : W | ∃ C : ℝ, ∀ f : StrongDual ℝ W, (f h) ^ 2 ≤ C * ∫ x, (f x) ^ 2 ∂ν} := by
  intro h hh
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hnot
  have q90 : ∀ n : ℕ, ∃ f : StrongDual ℝ W, f h = 1 ∧ ∫ x, (f x) ^ 2 ∂ν ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    obtain ⟨f₀, hf₀⟩ := hnot ((4 : ℝ) ^ (n + 1))
    have q27 : 0 ≤ ∫ x, (f₀ x) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have q85 : 0 ≤ (4 : ℝ) ^ (n + 1) := by positivity
    have hf₀_sq_pos : 0 < (f₀ h) ^ 2 := lt_of_le_of_lt (mul_nonneg q85 q27) hf₀
    have hf₀_ne : f₀ h ≠ 0 := fun hz => by simp [hz] at hf₀_sq_pos
    refine ⟨(f₀ h)⁻¹ • f₀, ?_, ?_⟩
    · simp [inv_mul_cancel₀ hf₀_ne]
    · have q101 : ∫ x, (((f₀ h)⁻¹ • f₀) x) ^ 2 ∂ν = (f₀ h)⁻¹ ^ 2 * ∫ x, (f₀ x) ^ 2 ∂ν := by
        simp only [smul_apply, smul_eq_mul, mul_pow]
        exact integral_const_mul _ _
      rw [q101, inv_pow]
      have hdiv : ∫ x, (f₀ x) ^ 2 ∂ν < (f₀ h) ^ 2 / (4 : ℝ) ^ (n + 1) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      calc ((f₀ h) ^ 2)⁻¹ * ∫ x, (f₀ x) ^ 2 ∂ν
          ≤ ((f₀ h) ^ 2)⁻¹ * ((f₀ h) ^ 2 / (4 : ℝ) ^ (n + 1)) := by gcongr
        _ = ((4 : ℝ) ^ (n + 1))⁻¹ := by field_simp
        _ ≤ ((4 : ℝ) ^ n)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
        _ = (1 / 4 : ℝ) ^ n := by simp [one_div]
  choose q5 hf_h hf_L2 using q90
  let L : Submodule ℝ W :=
    { carrier := {x : W | Tendsto (fun n => q5 n x) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun hx hy => by simpa [map_add] using hx.add hy
      smul_mem' := fun c _ hx => by simpa [map_smul, smul_eq_mul] using hx.const_mul c }
  have q9 : MeasurableSet (L : Set W) :=
    measurableSet_tendsto (𝓝 (0 : ℝ)) (fun n => (q5 n).continuous.measurable)
  have q25 : ν (L : Set W) = 1 := by
    have q71 : ∀ n : ℕ, AEMeasurable (fun x => ENNReal.ofReal ((q5 n x) ^ 2)) ν := fun n =>
      (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
    have q50 : ∫⁻ x, (∑' n, ENNReal.ofReal ((q5 n x) ^ 2)) ∂ν =
        ∑' n, ∫⁻ x, ENNReal.ofReal ((q5 n x) ^ 2) ∂ν :=
      lintegral_tsum q71
    have q80 : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal ((q5 n x) ^ 2) ∂ν ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
      intro n
      have q61 : Integrable (fun x => (q5 n x) ^ 2) ν :=
        (IsGaussian.memLp_dual ν (q5 n) 2 (by simp)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal q61 (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hf_L2 n)
    have q48 : (∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) < ⊤ := by
      have q96 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) q96]
      exact ENNReal.ofReal_lt_top
    have q49 : ∫⁻ x, (∑' n, ENNReal.ofReal ((q5 n x) ^ 2)) ∂ν < ⊤ :=
      lt_of_le_of_lt (q50 ▸ ENNReal.tsum_le_tsum q80) q48
    have q68 : ∀ᵐ x ∂ν, ∑' n, ENNReal.ofReal ((q5 n x) ^ 2) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum q71) q49.ne
    have q55 : ∀ᵐ x ∂ν, x ∈ (L : Set W) := by
      filter_upwards [q68] with x hx
      have q59 : Summable (fun n : ℕ => ((q5 n x) ^ 2).toNNReal) := by
        rw [← ENNReal.tsum_coe_ne_top_iff_summable]
        exact hx.ne
      have q73 : Summable (fun n : ℕ => (q5 n x) ^ 2) := by
        simpa [Real.coe_toNNReal _ (sq_nonneg _)] using NNReal.summable_coe.mpr q59
      have q42 : Tendsto (fun n : ℕ => (q5 n x) ^ 2) atTop (𝓝 0) :=
        q73.tendsto_atTop_zero
      have q116 : Tendsto (fun n : ℕ => |q5 n x|) atTop (𝓝 0) := by
        have q91 := (Real.continuous_sqrt.tendsto 0).comp q42
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using q91
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using q116)
    have q79 : ν (L : Set W)ᶜ = 0 := ae_iff.mp q55
    exact (prob_compl_eq_zero_iff q9).mp q79
  have hhL : h ∈ (L : Set W) := Set.mem_iInter₂.mp hh L ⟨q9, q25⟩
  have h10 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simp [L, hf_h] at hhL
  exact one_ne_zero (tendsto_const_nhds_iff.mp h10)

private lemma q6 {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν] (q8 : (∫ x, x ∂ν) = 0) :
    {h : W | ∃ C : ℝ, ∀ f : StrongDual ℝ W, (f h) ^ 2 ≤ C * ∫ x, (f x) ^ 2 ∂ν} ⊆
      ⋂ L ∈ {L : Submodule ℝ W | MeasurableSet (L : Set W) ∧ ν (L : Set W) = 1},
        (L : Set W) := by
  intro h ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0
  have q41 : 0 ≤ C := le_max_right _ _
  have hC : ∀ f : StrongDual ℝ W, (f h) ^ 2 ≤ C * ∫ x, (f x) ^ 2 ∂ν := fun f =>
    (hC₀ f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun _ => sq_nonneg _))
  let q0 : StrongDual ℝ W →ₗ[ℝ] Lp ℝ 2 ν := StrongDual.toLpₗ ν 2
  have q14 : MemLp (id : W → W) 2 ν := IsGaussian.memLp_two_id
  have q26 : ∀ f : StrongDual ℝ W,
      q0 f = MemLp.toLp f (q14.continuousLinearMap_comp f) := fun f =>
    StrongDual.toLpₗ_apply q14 f
  have q12 : ∀ f : StrongDual ℝ W, (q0 f : W → ℝ) =ᵐ[ν] f := fun f => by
    rw [q26 f]
    exact (q14.continuousLinearMap_comp f).coeFn_toLp
  have q20 : ∀ f : StrongDual ℝ W, ‖q0 f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
    intro f
    rw [← real_inner_self_eq_norm_sq (q0 f), MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [q12 f] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  let S : Submodule ℝ (Lp ℝ 2 ν) := LinearMap.range q0
  let K : Submodule ℝ (Lp ℝ 2 ν) := S.topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  have hφ₀_wd : ∀ {f₁ f₂ : StrongDual ℝ W}, q0 f₁ = q0 f₂ → f₁ h = f₂ h := by
    intro f₁ f₂ heq
    have q86 : q0 (f₁ - f₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have q95 : ∫ x, ((f₁ - f₂) x) ^ 2 ∂ν = 0 := by
      rw [← q20 (f₁ - f₂), q86, norm_zero, sq, mul_zero]
    have q110 : (f₁ h - f₂ h) ^ 2 ≤ 0 := by
      have := hC (f₁ - f₂)
      rw [q95, mul_zero] at this
      exact this
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm q110 (sq_nonneg _)))
  let φ₀Fun : S → ℝ := fun u => (Classical.choose u.2) h
  have hφ₀_apply : ∀ f : StrongDual ℝ W,
      φ₀Fun ⟨q0 f, ⟨f, rfl⟩⟩ = f h := fun f =>
    hφ₀_wd (Classical.choose_spec (⟨f, rfl⟩ : q0 f ∈ LinearMap.range q0))
  let φ₀Lin : S →ₗ[ℝ] ℝ :=
    { toFun := φ₀Fun
      map_add' := by
        rintro ⟨u, f₁, rfl⟩ ⟨v, f₂, rfl⟩
        have q115 : (⟨q0 f₁, ⟨f₁, rfl⟩⟩ + ⟨q0 f₂, ⟨f₂, rfl⟩⟩ : S) =
            ⟨q0 (f₁ + f₂), ⟨f₁ + f₂, rfl⟩⟩ := by
          ext; simp [map_add]
        rw [q115, hφ₀_apply (f₁ + f₂), hφ₀_apply f₁, hφ₀_apply f₂]
        simp
      map_smul' := by
        rintro c ⟨u, f, rfl⟩
        have q92 : c • (⟨q0 f, ⟨f, rfl⟩⟩ : S) =
            ⟨q0 (c • f), ⟨c • f, rfl⟩⟩ := by
          ext; simp [map_smul]
        rw [q92, hφ₀_apply (c • f), hφ₀_apply f]
        simp [smul_eq_mul] }
  let φ₀ : S →L[ℝ] ℝ := φ₀Lin.mkContinuous (Real.sqrt C) (by
    rintro ⟨u, f, rfl⟩
    change |φ₀Fun ⟨q0 f, ⟨f, rfl⟩⟩| ≤ Real.sqrt C * ‖(⟨q0 f, ⟨f, rfl⟩⟩ : S)‖
    rw [hφ₀_apply f]
    have hsq : (f h) ^ 2 ≤ (Real.sqrt C * ‖q0 f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt q41, q20 f]
      exact hC f
    have q104 : |f h| ≤ |Real.sqrt C * ‖q0 f‖| := sq_le_sq.mp hsq
    simpa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))] using q104)
  let eSK : S →L[ℝ] K :=
    { toFun := fun u => ⟨u.1, S.le_topologicalClosure u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := Continuous.subtype_mk continuous_subtype_val _ }
  have q31 : DenseRange eSK := by
    rw [denseRange_iff_closure_range]
    ext ⟨y, hy⟩
    simp only [Set.mem_univ, iff_true]
    change y ∈ (S.topologicalClosure : Set (Lp ℝ 2 ν)) at hy
    rw [Submodule.topologicalClosure_coe] at hy
    rw [Metric.mem_closure_iff] at hy ⊢
    intro ε hε
    obtain ⟨s, hsS, q46⟩ := hy ε hε
    refine ⟨eSK ⟨s, hsS⟩, ⟨⟨s, hsS⟩, rfl⟩, ?_⟩
    simpa [eSK, Subtype.dist_eq] using q46
  have q38 : IsUniformInducing eSK :=
    Isometry.isUniformInducing fun _ _ => rfl
  let φ : K →L[ℝ] ℝ := φ₀.extend eSK
  have hφ_eq : ∀ f : StrongDual ℝ W,
      φ ⟨q0 f, S.le_topologicalClosure ⟨f, rfl⟩⟩ = f h := by
    intro f
    have heq := ContinuousLinearMap.extend_eq φ₀ q31 q38 ⟨q0 f, ⟨f, rfl⟩⟩
    simpa [eSK, φ, φ₀, φ₀Lin, hφ₀_apply] using heq
  let ξK : K := (InnerProductSpace.toDual ℝ K).symm φ
  let ξ : Lp ℝ 2 ν := ξK.1
  have hξ_mem : ξ ∈ (K : Set (Lp ℝ 2 ν)) := ξK.2
  have hξ_ae_m : AEStronglyMeasurable (ξ : W → ℝ) ν := Lp.aestronglyMeasurable ξ
  have hξ_memLp : MemLp (ξ : W → ℝ) 2 ν := Lp.memLp ξ
  have hξ_inner : ∀ f : StrongDual ℝ W, ∫ x, ξ x * f x ∂ν = f h := by
    intro f
    let uK : K := ⟨q0 f, S.le_topologicalClosure ⟨f, rfl⟩⟩
    have h1 : ⟪ξK, uK⟫ = φ uK := by
      simp [ξK]
    rw [hφ_eq f] at h1
    have h2 : ⟪ξ, q0 f⟫ = ⟪ξK, uK⟫ := rfl
    rw [← h2, MeasureTheory.L2.inner_def] at h1
    have q24 : ∀ᵐ x ∂ν, ⟪ξ x, (q0 f) x⟫ = ξ x * f x := by
      filter_upwards [q12 f] with x hx
      rw [hx, real_inner_eq_re_inner]
      simp [RCLike.inner_apply, mul_comm]
    rw [← integral_congr_ae q24]
    exact h1
  have q62 : ∃ q5 : ℕ → StrongDual ℝ W,
      Tendsto (fun n => q0 (q5 n)) atTop (𝓝 ξ) := by
    have hcl : ξ ∈ closure (S : Set (Lp ℝ 2 ν)) := by
      change ξ ∈ (S.topologicalClosure : Set (Lp ℝ 2 ν)) at hξ_mem
      rw [Submodule.topologicalClosure_coe] at hξ_mem
      exact hξ_mem
    have q63 : ∀ n : ℕ, ∃ f : StrongDual ℝ W,
        dist (q0 f) ξ < 1 / (n + 1 : ℝ) := by
      intro n
      obtain ⟨u, huS, q46⟩ := Metric.mem_closure_iff.mp hcl (1 / (n + 1 : ℝ)) (by positivity)
      obtain ⟨f, rfl⟩ := huS
      exact ⟨f, by rw [dist_comm]; exact q46⟩
    choose q5 hf_seq using q63
    refine ⟨q5, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hf_seq n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨q5, q36⟩ := q62
  have q53 : TendstoInMeasure ν (fun n x => (q5 n) x) atTop (ξ : W → ℝ) := by
    have q39 : TendstoInMeasure ν (fun n => ((q0 (q5 n) : Lp ℝ 2 ν) : W → ℝ))
        atTop (ξ : W → ℝ) :=
      tendstoInMeasure_of_tendsto_Lp q36
    refine fun ε hε => (q39 ε hε).congr fun n => measure_congr ?_
    filter_upwards [q12 (q5 n)] with x hx
    change (ε ≤ edist ((q0 (q5 n) : Lp ℝ 2 ν) x) (ξ x)) =
      (ε ≤ edist ((q5 n) x) (ξ x))
    rw [hx]
  obtain ⟨φ_sub, hφ_mono, hφ_ae⟩ := q53.exists_seq_tendsto_ae
  let g : ℕ → StrongDual ℝ W := fun k => q5 (φ_sub k)
  have q15 : Tendsto (fun k => q0 (g k)) atTop (𝓝 ξ) :=
    q36.comp hφ_mono.tendsto_atTop
  have q16 : Tendsto (fun k => ∫ x, (g k x) ^ 2 ∂ν) atTop (𝓝 (‖ξ‖ ^ 2)) := by
    have q93 : Tendsto (fun k => ‖q0 (g k)‖ ^ 2) atTop (𝓝 (‖ξ‖ ^ 2)) :=
      ((continuous_norm.pow 2).continuousAt.tendsto).comp q15
    simpa [q20] using q93
  have q23 : Tendsto (fun k => ∫ x, (g k x - ξ x) ^ 2 ∂ν) atTop (𝓝 0) := by
    have q74 : Tendsto (fun k => ‖q0 (g k) - ξ‖ ^ 2) atTop (𝓝 0) := by
      simpa using (q15.sub_const ξ).norm.pow 2
    refine q74.congr fun k => ?_
    have q121 : ((q0 (g k) - ξ : Lp ℝ 2 ν) : W → ℝ) =ᵐ[ν] fun x => g k x - ξ x := by
      filter_upwards [q12 (g k), Lp.coeFn_sub (q0 (g k)) ξ] with x hx1 hx2
      rw [hx2, Pi.sub_apply, hx1]
    rw [← real_inner_self_eq_norm_sq (q0 (g k) - ξ), MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [q121] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hξ_exp2_int : Integrable (fun x => Real.exp (2 * ξ x)) ν := by
    have q67 : ∀ k, ∫⁻ x, ENNReal.ofReal (Real.exp (2 * g k x)) ∂ν =
        ENNReal.ofReal (Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν)) := by
      intro k
      have q77 : Integrable (fun x => Real.exp (2 * g k x)) ν :=
        q1 ν (g k) 2
      rw [← ofReal_integral_eq_lintegral_ofReal q77 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      rw [q19 ν q8 (g k) 2]
      ring_nf
    have q51 : Tendsto (fun k => ENNReal.ofReal (Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν)))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (2 * ‖ξ‖ ^ 2)))) := by
      have hc : Continuous (fun r : ℝ => ENNReal.ofReal (Real.exp (2 * r))) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      exact (hc.continuousAt.tendsto).comp q16
    have q28 : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * ξ x)) ∂ν ≤
        ENNReal.ofReal (Real.exp (2 * ‖ξ‖ ^ 2)) := by
      have q56 : ∀ᵐ x ∂ν, Tendsto (fun k => ENNReal.ofReal (Real.exp (2 * g k x)))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (2 * ξ x)))) := by
        filter_upwards [hφ_ae] with x hx
        have hc : Continuous (fun r : ℝ => ENNReal.ofReal (Real.exp (2 * r))) :=
          ENNReal.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        exact (hc.continuousAt.tendsto).comp hx
      have q64 := lintegral_liminf_le (μ := ν) (u := atTop)
        (f := fun k x => ENNReal.ofReal (Real.exp (2 * g k x)))
        (fun k => Measurable.ennreal_ofReal
          (Real.continuous_exp.measurable.comp (measurable_const.mul (g k).continuous.measurable)))
      have q69 : (fun x => ENNReal.ofReal (Real.exp (2 * ξ x))) =ᵐ[ν]
          (fun x => liminf (fun k => ENNReal.ofReal (Real.exp (2 * g k x))) atTop) := by
        filter_upwards [q56] with x hx
        exact hx.liminf_eq.symm
      rw [lintegral_congr_ae q69]
      refine q64.trans ?_
      simp_rw [q67]
      exact q51.liminf_eq.le
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hξ_ae_m, ?_⟩
    have q103 : HasFiniteIntegral (fun x => Real.exp (2 * ξ x)) ν := by
      rw [HasFiniteIntegral]
      have q65 : (fun x => (‖Real.exp (2 * ξ x)‖ₑ : ℝ≥0∞)) =
          fun x => ENNReal.ofReal (Real.exp (2 * ξ x)) := by
        ext x
        rw [Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
      rw [q65]
      exact lt_of_le_of_lt q28 ENNReal.ofReal_lt_top
    exact q103
  have hξ_exp_int : Integrable (fun x => Real.exp (ξ x)) ν := by
    refine ((integrable_const (1 : ℝ)).add hξ_exp2_int).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable hξ_ae_m) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsq : Real.exp (ξ x) ≤ 1 + Real.exp (2 * ξ x) := by
      by_cases h0 : ξ x ≤ 0
      · have hle1 : Real.exp (ξ x) ≤ 1 := Real.exp_le_one_iff.mpr h0
        linarith [Real.exp_pos (2 * ξ x)]
      · have hge0 : 0 < ξ x := lt_of_not_ge h0
        have hle2 : Real.exp (ξ x) ≤ Real.exp (2 * ξ x) := Real.exp_le_exp.mpr (by linarith)
        linarith
    exact hsq
  have hξ_char : ∀ L : StrongDual ℝ W,
      ∫ x, cexp ((ξ x : ℂ) + I * (L x : ℂ)) ∂ν =
        cexp (((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((L h : ℝ) : ℂ) - ((Var[L; ν] : ℝ) : ℂ) / 2) := by
    intro L
    have q37 : Tendsto (fun k => ∫ x, g k x * L x ∂ν) atTop (𝓝 (L h)) := by
      have q102 : Tendsto (fun k => ⟪q0 (g k), q0 L⟫) atTop
          (𝓝 ⟪ξ, q0 L⟫) :=
        (q15.inner tendsto_const_nhds)
      have q81 : ∀ k, ⟪q0 (g k), q0 L⟫ = ∫ x, g k x * L x ∂ν := by
        intro k
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [q12 (g k), q12 L] with x hx1 hx2
        simp [hx1, hx2, mul_comm]
      have q54 : ⟪ξ, q0 L⟫ = L h := by
        rw [MeasureTheory.L2.inner_def]
        have q24 : ∀ᵐ x ∂ν, ⟪ξ x, (q0 L) x⟫ = ξ x * L x := by
          filter_upwards [q12 L] with x hx2
          simp [hx2, mul_comm]
        rw [integral_congr_ae q24, hξ_inner L]
      simpa [q81, q54] using q102
    have q33 : Tendsto (fun k => ∫ x, cexp ((g k x : ℂ) + I * (L x : ℂ)) ∂ν) atTop
        (𝓝 (cexp (((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((L h : ℝ) : ℂ) -
          ((Var[L; ν] : ℝ) : ℂ) / 2))) := by
      simp_rw [q7 ν q8 _ L,
        ← q2 ν q8 L]
      have ht1 : Tendsto (fun k => ((∫ x, (g k x) ^ 2 ∂ν : ℝ) : ℂ) / 2) atTop
          (𝓝 (((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp q16).div_const 2
      have ht2 : Tendsto (fun k => I * ((∫ x, g k x * L x ∂ν : ℝ) : ℂ)) atTop
          (𝓝 (I * ((L h : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp q37).const_mul I
      exact ((ht1.add ht2).sub_const (((Var[L; ν] : ℝ) : ℂ) / 2)).cexp
    have q34 : Tendsto (fun k => ∫ x, cexp ((g k x : ℂ) + I * (L x : ℂ)) ∂ν) atTop
        (𝓝 (∫ x, cexp ((ξ x : ℂ) + I * (L x : ℂ)) ∂ν)) := by
      have hint_ξL : Integrable (fun x => cexp ((ξ x : ℂ) + I * (L x : ℂ))) ν := by
        refine hξ_exp_int.mono' ?_ ?_
        · exact (Complex.continuous_exp.comp_aestronglyMeasurable
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable hξ_ae_m).add
              (Continuous.aestronglyMeasurable (by fun_prop))))
        · filter_upwards with x
          rw [Complex.norm_exp]
          simp
      have q35 : ∀ k, Integrable (fun x => cexp ((g k x : ℂ) + I * (L x : ℂ))) ν := by
        intro k
        refine (q1 ν (g k) 1).mono' (by fun_prop) ?_
        filter_upwards with x
        rw [Complex.norm_exp]
        simp
      have q13 : ∀ k, Integrable (fun x => (Real.exp (g k x) + Real.exp (ξ x)) ^ 2) ν := by
        intro k
        have h1 : Integrable (fun x => Real.exp (2 * g k x)) ν :=
          q1 ν (g k) 2
        refine ((h1.const_mul 2).add (hξ_exp2_int.const_mul 2)).mono' ?_ ?_
        · exact (((Real.continuous_exp.comp (g k).continuous).aestronglyMeasurable.add
            (Real.continuous_exp.comp_aestronglyMeasurable hξ_ae_m)).pow 2)
        · filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have ha : (Real.exp (g k x)) ^ 2 = Real.exp (2 * g k x) := by
            rw [← Real.exp_nat_mul]; ring_nf
          have hb : (Real.exp (ξ x)) ^ 2 = Real.exp (2 * ξ x) := by
            rw [← Real.exp_nat_mul]; ring_nf
          have q30 := sq_nonneg (Real.exp (g k x) - Real.exp (ξ x))
          rw [sub_sq, ha, hb] at q30
          rw [add_sq, ha, hb]
          dsimp only [Pi.add_apply]
          linarith
      obtain ⟨K_bnd, q82, q83⟩ : ∃ K_bnd : ℝ, 0 < K_bnd ∧
          ∀ᶠ k in atTop, ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν ≤ K_bnd := by
        have q40 : ∀ k, ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν ≤
            2 * Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν) + 2 * ∫ x, Real.exp (2 * ξ x) ∂ν := by
          intro k
          have h1 : Integrable (fun x => Real.exp (2 * g k x)) ν :=
            q1 ν (g k) 2
          have q119 : ∀ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ≤
              2 * Real.exp (2 * g k x) + 2 * Real.exp (2 * ξ x) := by
            intro x
            have ha : (Real.exp (g k x)) ^ 2 = Real.exp (2 * g k x) := by
              rw [← Real.exp_nat_mul]; ring_nf
            have hb : (Real.exp (ξ x)) ^ 2 = Real.exp (2 * ξ x) := by
              rw [← Real.exp_nat_mul]; ring_nf
            nlinarith [sq_nonneg (Real.exp (g k x) - Real.exp (ξ x)), ha, hb]
          calc ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν
              ≤ ∫ x, (2 * Real.exp (2 * g k x) + 2 * Real.exp (2 * ξ x)) ∂ν :=
                integral_mono (q13 k) ((h1.const_mul 2).add (hξ_exp2_int.const_mul 2)) q119
            _ = 2 * ∫ x, Real.exp (2 * g k x) ∂ν + 2 * ∫ x, Real.exp (2 * ξ x) ∂ν := by
                rw [integral_add (h1.const_mul 2) (hξ_exp2_int.const_mul 2),
                  integral_const_mul, integral_const_mul]
            _ = 2 * Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν) + 2 * ∫ x, Real.exp (2 * ξ x) ∂ν := by
                rw [q19 ν q8 (g k) 2]
                ring_nf
        have hev : ∀ᶠ k in atTop, ∫ x, (g k x) ^ 2 ∂ν ≤ ‖ξ‖ ^ 2 + 1 :=
          q16 (Iic_mem_nhds (by linarith))
        refine ⟨2 * Real.exp (2 * (‖ξ‖ ^ 2 + 1)) + 2 * ∫ x, Real.exp (2 * ξ x) ∂ν + 1,
          by positivity, ?_⟩
        filter_upwards [hev] with k hk
        refine (q40 k).trans ?_
        have hexp_le : Real.exp (2 * ∫ x, (g k x) ^ 2 ∂ν) ≤ Real.exp (2 * (‖ξ‖ ^ 2 + 1)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      rw [Metric.tendsto_atTop]
      intro δ hδ
      let ε : ℝ := δ / (4 * K_bnd)
      have hε : 0 < ε := by positivity
      have q45 : ∀ᶠ k in atTop, ∫ x, (g k x - ξ x) ^ 2 ∂ν < ε * (δ / 4) :=
        q23 (gt_mem_nhds (by positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (q45.and q83)
      refine ⟨N, fun k hk => ?_⟩
      obtain ⟨q47, q105⟩ := hN k hk
      rw [dist_eq_norm, ← integral_sub (q35 k) hint_ξL]
      have q118 : ∀ x, ‖cexp ((g k x : ℂ) + I * (L x : ℂ)) -
          cexp ((ξ x : ℂ) + I * (L x : ℂ))‖ ≤
          (1 / ε) * (g k x - ξ x) ^ 2 + ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 := by
        intro x
        rw [Complex.exp_add, Complex.exp_add, ← sub_mul, norm_mul]
        have q70 : ‖cexp (I * (L x : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [q70, mul_one, ← ofReal_exp, ← ofReal_exp, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        refine (q17 (g k x) (ξ x)).trans ?_
        have hsq : 0 ≤ ((1 / Real.sqrt ε) * |g k x - ξ x| -
            Real.sqrt ε * (Real.exp (g k x) + Real.exp (ξ x))) ^ 2 := sq_nonneg _
        have h_expand : ((1 / Real.sqrt ε) * |g k x - ξ x| -
            Real.sqrt ε * (Real.exp (g k x) + Real.exp (ξ x))) ^ 2 =
            (1 / ε) * (g k x - ξ x) ^ 2 + ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 -
            2 * (|g k x - ξ x| * (Real.exp (g k x) + Real.exp (ξ x))) := by
          have q60 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
          have q122 : (1 / Real.sqrt ε) * Real.sqrt ε = 1 :=
            one_div_mul_cancel q60.ne'
          rw [sub_sq, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hε.le, sq_abs]
          calc (1 / ε) * (g k x - ξ x) ^ 2 -
                2 * ((1 / Real.sqrt ε) * |g k x - ξ x|) *
                  (Real.sqrt ε * (Real.exp (g k x) + Real.exp (ξ x))) +
                ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2
              = (1 / ε) * (g k x - ξ x) ^ 2 + ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 -
                  2 * ((1 / Real.sqrt ε) * Real.sqrt ε) *
                    (|g k x - ξ x| * (Real.exp (g k x) + Real.exp (ξ x))) := by ring
            _ = _ := by rw [q122, mul_one]
        linarith [mul_nonneg (abs_nonneg (g k x - ξ x))
          (add_pos (Real.exp_pos (g k x)) (Real.exp_pos (ξ x))).le]
      have q18 : Integrable (fun x => (g k x - ξ x) ^ 2) ν :=
        ((q14.continuousLinearMap_comp (g k)).sub hξ_memLp).integrable_sq
      have q44 : Integrable (fun x =>
          (1 / ε) * (g k x - ξ x) ^ 2 + ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2) ν :=
        (q18.const_mul _).add ((q13 k).const_mul _)
      calc ‖∫ x, (cexp ((g k x : ℂ) + I * (L x : ℂ)) - cexp ((ξ x : ℂ) + I * (L x : ℂ))) ∂ν‖
          ≤ ∫ x, ‖cexp ((g k x : ℂ) + I * (L x : ℂ)) - cexp ((ξ x : ℂ) + I * (L x : ℂ))‖ ∂ν :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, ((1 / ε) * (g k x - ξ x) ^ 2 +
              ε * (Real.exp (g k x) + Real.exp (ξ x)) ^ 2) ∂ν :=
            integral_mono ((q35 k).sub hint_ξL).norm q44 q118
        _ = (1 / ε) * ∫ x, (g k x - ξ x) ^ 2 ∂ν +
              ε * ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν := by
            rw [integral_add (q18.const_mul _) ((q13 k).const_mul _),
              integral_const_mul, integral_const_mul]
        _ < (1 / ε) * (ε * (δ / 4)) + ε * K_bnd := by
            have h1_lt : (1 / ε) * ∫ x, (g k x - ξ x) ^ 2 ∂ν < (1 / ε) * (ε * (δ / 4)) :=
              mul_lt_mul_of_pos_left q47 (by positivity)
            have h2_le : ε * ∫ x, (Real.exp (g k x) + Real.exp (ξ x)) ^ 2 ∂ν ≤ ε * K_bnd :=
              mul_le_mul_of_nonneg_left q105 hε.le
            linarith
        _ = δ / 4 + δ / 4 := by
            have hεK : ε * K_bnd = δ / 4 := by
              dsimp [ε]
              have hne : K_bnd ≠ 0 := q82.ne'
              field_simp [hne]
            have h1ε : (1 / ε) * (ε * (δ / 4)) = δ / 4 := by
              rw [← mul_assoc, one_div_mul_cancel hε.ne', one_mul]
            rw [hεK, h1ε]
        _ < δ := by linarith
    exact tendsto_nhds_unique q34 q33
  let ρ : W → ℝ := fun x => Real.exp (ξ x - ‖ξ‖ ^ 2 / 2)
  have hρ_aem : AEMeasurable ρ ν :=
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).comp_aestronglyMeasurable
      hξ_ae_m).aemeasurable
  have hρ_int : Integrable ρ ν := by
    have q66 : ρ = fun x => Real.exp (-(‖ξ‖ ^ 2 / 2)) * Real.exp (ξ x) := by
      ext x; dsimp only [ρ]; rw [← Real.exp_add]; congr 1; ring
    rw [q66]
    exact hξ_exp_int.const_mul _
  have hρ_int_one : ∫ x, ρ x ∂ν = 1 := by
    have h0 := hξ_char 0
    simp only [zero_apply, ofReal_zero, mul_zero, add_zero] at h0
    have q87 : Var[(0 : StrongDual ℝ W); ν] = 0 := by simp
    rw [q87, ofReal_zero, zero_div, sub_zero] at h0
    have q66 : (∫ x, (ρ x : ℂ) ∂ν) =
        (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) * ∫ x, cexp (ξ x : ℂ) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [ρ]
      rw [← ofReal_exp (ξ x), ← ofReal_mul, ← Real.exp_add]
      congr 1; ring_nf
    rw [h0] at q66
    have q99 : (∫ x, (ρ x : ℂ) ∂ν) = 1 := by
      rw [q66, ← ofReal_ofNat, ← ofReal_div, ← ofReal_exp, ← ofReal_mul, ← Real.exp_add]
      simp
    have q117 : ((∫ x, ρ x ∂ν : ℝ) : ℂ) = (1 : ℂ) := by
      rw [← integral_complex_ofReal]
      exact q99
    exact Complex.ofReal_injective q117
  let ν' : Measure W := ν.withDensity (fun x => ENNReal.ofReal (ρ x))
  have hν'_prob : IsProbabilityMeasure ν' := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    rw [hρ_int_one, ENNReal.ofReal_one]
  have hν_map_eq : ν.map (fun x => x + h) = ν' := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_map_add_const, IsGaussian.charFunDual_eq, integral_complex_ofReal,
      q3 ν q8 L, ofReal_zero, zero_mul, zero_sub]
    rw [charFunDual_apply, integral_withDensity_eq_integral_toReal_smul₀ hρ_aem.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have q52 : (∫ x, (ENNReal.ofReal (ρ x)).toReal • cexp ((L x : ℂ) * I) ∂ν) =
        (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) * ∫ x, cexp ((ξ x : ℂ) + I * (L x : ℂ)) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos (ξ x - ‖ξ‖ ^ 2 / 2)).le, Complex.real_smul]
      rw [Complex.exp_add, ← ofReal_exp (ξ x), ← mul_assoc, ← ofReal_mul]
      have q100 : ρ x = Real.exp (-(‖ξ‖ ^ 2 / 2)) * Real.exp (ξ x) := by
        dsimp only [ρ]; rw [← Real.exp_add]; congr 1; ring
      rw [← q100, mul_comm (L x : ℂ) I]
    rw [q52, hξ_char L, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine Set.mem_iInter₂.mpr fun L_sub ⟨q9, q25⟩ => ?_
  have q29 : ν (L_sub : Set W)ᶜ = 0 := (prob_compl_eq_zero_iff q9).mpr q25
  have hν'_ac : ν' ≪ ν := withDensity_absolutelyContinuous _ _
  have h_compl0' : ν' (L_sub : Set W)ᶜ = 0 := hν'_ac q29
  have hν'_prob_L : ν' (L_sub : Set W) = 1 := (prob_compl_eq_zero_iff q9).mp h_compl0'
  have q75 : ν ((fun x => x + h) ⁻¹' (L_sub : Set W)) = 1 := by
    rw [← Measure.map_apply (continuous_add_const h).measurable q9, hν_map_eq]
    exact hν'_prob_L
  have q43 : ν ((L_sub : Set W) ∩ ((fun x => x + h) ⁻¹' (L_sub : Set W))) = 1 := by
    have q32 : ν ((fun x => x + h) ⁻¹' (L_sub : Set W))ᶜ = 0 :=
      (prob_compl_eq_zero_iff (q9.preimage (continuous_add_const h).measurable)).mpr
        q75
    have q22 : ν ((L_sub : Set W) ∩ ((fun x => x + h) ⁻¹' (L_sub : Set W)))ᶜ = 0 := by
      rw [Set.compl_inter]
      exact measure_union_null q29 q32
    exact (prob_compl_eq_zero_iff
      (q9.inter (q9.preimage (continuous_add_const h).measurable))).mp
      q22
  have hne : ((L_sub : Set W) ∩ ((fun x => x + h) ⁻¹' (L_sub : Set W))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at q43
    exact zero_ne_one q43
  obtain ⟨y, hyL, q108⟩ := hne
  have q109 : (y + h) - y ∈ L_sub := L_sub.sub_mem q108 hyL
  simpa [add_sub_cancel_left] using q109

theorem main_aux : type_of% @OMA.S_mo_140278.main := by
  intro W _ _ _ _ _ _ ν _ q8
  exact Set.Subset.antisymm
    (q4 ν)
    (q6 ν q8)

end OMA.P_mo_140278

theorem OMA.solution : type_of% @OMA.S_mo_140278.main :=
  OMA.P_mo_140278.main_aux
