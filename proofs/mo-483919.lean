import OMAStatements.S_mo_483919
import Mathlib

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_483919
open scoped Topology

lemma sym {V : Type} [AddCommGroup V] [MeasurableSpace V] [MeasurableNeg V] {μ : Measure V}
    {N : V → ℝ} (hS : MeasurePreserving (fun g : V => -g) μ μ) (hN : ∀ x, N (-x) = N x) (x : V) :
    ∫ g, N (g + -x) ∂μ = ∫ g, N (g + x) ∂μ := by
  have := hS.integral_comp (MeasurableEquiv.neg V).measurableEmbedding (fun g => N (g + x))
  rw [← this]
  congr 1
  funext g
  show N (g + -x) = N (-g + x)
  rw [← hN]
  congr 1
  abel

lemma sym2 {V : Type} [AddCommGroup V] [MeasurableSpace V] [MeasurableNeg V] {μ : Measure V}
    {N : V → ℝ} (hS : MeasurePreserving (fun g : V => -g) μ μ) (hN : ∀ x, N (-x) = N x) (x : V)
    (hI : Integrable N μ) (hs : ∀ v, Integrable (fun g => N (g + v)) μ) :
    increment μ N x = ∫ g, ((N (g + x) + N (g + -x)) / 2 - N g) ∂μ := by
  have ab : Integrable (fun g => (N (g + x) + N (g + -x)) / 2) μ := ((hs x).add (hs (-x))).div_const 2
  rw [integral_sub ab hI, integral_div, integral_add (hs x) (hs (-x)), sym hS hN]
  unfold increment
  ring

lemma shi {V : Type} [TopologicalSpace V] [AddCommGroup V] [ContinuousAdd V] [MeasurableSpace V]
    [OpensMeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ] {N : V → ℝ} (hc : Continuous N)
    (h0 : ∀ x, 0 ≤ N x) (hadd : ∀ x y, N (x + y) ≤ N x + N y) (hI : Integrable N μ) (v : V) :
    Integrable (fun g => N (g + v)) μ :=
  (hI.add (integrable_const (N v))).mono'
    (by fun_prop : Continuous fun g => N (g + v)).aestronglyMeasurable
    (ae_of_all _ fun g => by rw [Real.norm_of_nonneg (h0 _)]; exact hadd _ _)

lemma sb (t z : ℝ) (ht : |t| ≤ 1) (ht0 : t ≠ 0) :
    ‖((Real.exp (t * z - t ^ 2 / 2) + Real.exp ((-t) * z - (-t) ^ 2 / 2)) / 2 - 1) / t ^ 2‖ ≤
      2 * Real.exp 2 * (Real.exp (2 * z - 2 ^ 2 / 2) + Real.exp ((-2) * z - (-2) ^ 2 / 2)) + 1 / 2 := by
  have r : Real.exp 2 * (Real.exp (2 * z - 2 ^ 2 / 2) + Real.exp ((-2) * z - (-2) ^ 2 / 2))
      = Real.exp (2 * z) + Real.exp (-(2 * z)) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have l : Real.exp (t * z - t ^ 2 / 2) + Real.exp ((-t) * z - (-t) ^ 2 / 2)
      = Real.exp (-(t ^ 2 / 2)) * (Real.exp (t * z) + Real.exp (-(t * z))) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hP : Real.exp (t * z) + Real.exp (-(t * z)) = Real.exp |t * z| + Real.exp (-|t * z|) := by
    rcases abs_choice (t * z) with h | h
    · rw [h]
    · rw [h, neg_neg, add_comm]
  have hx0 : 0 ≤ |t * z| := abs_nonneg _
  have hxz : |t * z| ≤ |z| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg z) ht
  have hx2 : |t * z| ^ 2 = t ^ 2 * z ^ 2 := by rw [sq_abs, mul_pow]
  have key : Real.exp |t * z| + Real.exp (-|t * z|) - 2 ≤ 2 * (|t * z| ^ 2 * Real.exp |t * z|) := by
    generalize |t * z| = x at hx0 ⊢
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e2 : Real.exp x * Real.exp (-(2 * x)) = Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * x))) (Real.exp_pos x).le
    have h4 : Real.exp x - Real.exp (-x) ≤ 2 * x * Real.exp x := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 hx0
    nlinarith
  have hz2 : z ^ 2 ≤ 2 * Real.exp |z| := by
    have q := Real.quadratic_le_exp_of_nonneg (abs_nonneg z)
    rw [sq_abs] at q
    linarith [abs_nonneg z]
  have h5 : Real.exp |z| * Real.exp |z| ≤ Real.exp (2 * z) + Real.exp (-(2 * z)) := by
    rw [← Real.exp_add, show |z| + |z| = |2 * z| by rw [abs_mul, abs_two, two_mul]]
    rcases abs_choice (2 * z) with h | h <;> rw [h] <;>
      linarith [Real.exp_pos (2 * z), Real.exp_pos (-(2 * z))]
  have h6 : z ^ 2 * Real.exp |t * z| ≤ 2 * Real.exp |z| * Real.exp |z| :=
    mul_le_mul hz2 (Real.exp_le_exp.2 hxz) (Real.exp_pos _).le (by positivity)
  have h7 := mul_le_mul_of_nonneg_left
    (show z ^ 2 * Real.exp |t * z| ≤ 2 * (Real.exp (2 * z) + Real.exp (-(2 * z))) by linarith)
    (sq_nonneg t)
  rw [hx2, mul_assoc (t ^ 2), ← hP] at key
  have ht2 : 0 < t ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), div_le_iff₀ ht2, l,
    mul_assoc 2 (Real.exp 2), r, abs_le]
  have w1 : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have w2 := Real.add_one_le_exp (-(t ^ 2 / 2))
  have P2 : 2 ≤ Real.exp (t * z) + Real.exp (-(t * z)) := by
    linarith [Real.add_one_le_exp (t * z), Real.add_one_le_exp (-(t * z))]
  have m1 := mul_le_mul_of_nonneg_right w1 (show 0 ≤ Real.exp (t * z) + Real.exp (-(t * z)) by linarith)
  have m2 := mul_le_mul_of_nonneg_left P2 (Real.exp_pos (-(t ^ 2 / 2))).le
  have hS : 0 ≤ (Real.exp (2 * z) + Real.exp (-(2 * z))) * t ^ 2 := by positivity
  constructor <;> nlinarith

lemma sl (z : ℝ) : Tendsto (fun t : ℝ =>
    ((Real.exp (t * z - t ^ 2 / 2) + Real.exp ((-t) * z - (-t) ^ 2 / 2)) / 2 - 1) / t ^ 2)
    (nhdsWithin 0 {0}ᶜ) (𝓝 ((z ^ 2 - 1) / 2)) := by
  have a : HasDerivAt (fun t : ℝ => t * z / 2) (z / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z).div_const 2
  have t1 := (a.exp.sub a.neg.exp).tendsto_slope_zero
  have d2 : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have t2 := d2.tendsto_slope_zero
  have hu : Tendsto (fun t : ℝ => -(t ^ 2 / 2)) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((by fun_prop : Continuous fun t : ℝ => -(t ^ 2 / 2)).tendsto' 0 0 (by norm_num)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have hw : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (nhdsWithin 0 {0}ᶜ) (𝓝 1) :=
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(t ^ 2 / 2))).tendsto' 0 1 (by norm_num)).mono_left
      nhdsWithin_le_nhds
  have T := (hw.mul ((t1.pow 2).div_const 2)).add ((t2.comp hu).mul_const (-1 / 2))
  have v : (z ^ 2 - 1) / 2 = 1 * ((Real.exp (0 * z / 2) * (z / 2)
      - Real.exp (-(0 * z / 2)) * -(z / 2)) ^ 2 / 2) + 1 * (-1 / 2) := by
    simp only [zero_mul, zero_div, neg_zero, Real.exp_zero]; ring
  rw [v]
  refine T.congr' (Eventually.of_forall fun t => ?_)
  have l : Real.exp (t * z - t ^ 2 / 2) + Real.exp ((-t) * z - (-t) ^ 2 / 2)
      = Real.exp (-(t ^ 2 / 2)) * ((Real.exp (t * z / 2) - Real.exp (-(t * z / 2))) ^ 2 + 2) := by
    have e : Real.exp (t * z / 2) * Real.exp (-(t * z / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e2 : (Real.exp (t * z / 2) - Real.exp (-(t * z / 2))) ^ 2 + 2
        = Real.exp (t * z / 2 + t * z / 2) + Real.exp (-(t * z / 2) + -(t * z / 2)) := by
      rw [Real.exp_add, Real.exp_add]; linear_combination (-2 : ℝ) * e
    rw [e2, mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, zero_add, smul_eq_mul, zero_mul,
    zero_div, neg_zero, Real.exp_zero, sub_self, sub_zero, l]
  generalize Real.exp (-(t ^ 2 / 2)) = w
  generalize Real.exp (t * z / 2) - Real.exp (-(t * z / 2)) = D
  ring

theorem OMA.solution : type_of% @OMA.S_mo_483919.main := by
  have hn : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hid1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := IsGaussian.integrable_id
  refine ⟨?_, ?_⟩
  · intro E _ _ _ _ _ N hN
    obtain ⟨hc, h0, hz, hadd, hsm⟩ := hN
    dsimp only
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = (gaussianReal 0 1).prod (stdGaussian E) := ⟨_, rfl⟩
    rw [← hμ]
    have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
    have hm : ∀ t : ℝ, μ.map (fun g => g + (t, (0 : E)))
        = μ.withDensity (fun g => ENNReal.ofReal (Real.exp (t * g.1 - t ^ 2 / 2))) := by
      intro t
      have h1 : (gaussianReal 0 1).map (fun x => x + t) = (gaussianReal 0 1).withDensity
          (fun x => ENNReal.ofReal (Real.exp (t * x - t ^ 2 / 2))) := by
        rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
          gaussianReal_of_var_ne_zero _ one_ne_zero,
          ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
        congr 1
        funext x
        simp only [Pi.mul_apply, gaussianPDF]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        congr 1
        simp only [gaussianPDFReal, mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring
      have h2 := Measure.map_prod_map (gaussianReal 0 1) (stdGaussian E)
        (by fun_prop : Measurable fun x : ℝ => x + t) measurable_id
      rw [Measure.map_id, h1, prod_withDensity_left (by fun_prop)] at h2
      rw [hμ, h2]
      congr 1
      funext g
      exact Prod.ext rfl (add_zero _)
    have hν : MeasurePreserving (fun x : E => -x) (stdGaussian E) (stdGaussian E) := by
      refine ⟨measurable_neg, Measure.ext_of_charFun (funext fun t => ?_)⟩
      have e : (fun x : E => -x) = fun x => (-1 : ℝ) • x := by funext x; simp
      rw [e, charFun_map_smul, charFun_stdGaussian, charFun_stdGaussian, norm_smul]
      norm_num
    have hs : MeasurePreserving (fun g : ℝ × E => -g) μ μ := by rw [hμ]; exact hn.prod hν
    have hneg : ∀ x, N (-x) = N x := fun x => by simpa using hsm (-1) x
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      (f := fun w => N (0, w)) (by fun_prop : Continuous fun w : E => N (0, w)).continuousOn
    have hb : ∀ w : E, N (0, w) ≤ C * ‖w‖ := by
      intro w
      rcases eq_or_ne w 0 with rfl | hw
      · rw [norm_zero, mul_zero]; exact ((hz _).2 rfl).le
      · have h1 := hC (‖w‖⁻¹ • w) (by simp [norm_smul, hw])
        have h2 : N (0, w) = ‖w‖ * N (0, ‖w‖⁻¹ • w) := by
          have := hsm ‖w‖ (0, ‖w‖⁻¹ • w)
          rwa [Prod.smul_mk, smul_zero, smul_inv_smul₀ (norm_ne_zero_iff.2 hw), abs_norm] at this
        rw [h2, mul_comm C]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (norm_nonneg _)
    have hI : Integrable N μ := by
      have h1 : Integrable (fun g : ℝ × E => |g.1| * N (1, 0) + C * ‖g.2‖) μ := by
        rw [hμ]
        exact ((hid1.abs.comp_fst _).mul_const _).add
          (((IsGaussian.integrable_id (μ := stdGaussian E)).norm.comp_snd _).const_mul _)
      refine h1.mono' hc.aestronglyMeasurable (ae_of_all _ fun g => ?_)
      rw [Real.norm_of_nonneg (h0 _)]
      have h2 := hadd (g.1, 0) (0, g.2)
      have h3 := hsm g.1 (1, 0)
      have e1 : ((g.1, 0) : ℝ × E) + (0, g.2) = g := by simp
      have e2 : g.1 • ((1, 0) : ℝ × E) = (g.1, 0) := by simp
      rw [e1] at h2
      rw [e2] at h3
      linarith [hb g.2]
    have hsh := shi μ hc h0 hadd hI
    have hid : ∀ t : ℝ, ∫ g, N (g + (t, 0)) ∂μ = ∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * N g ∂μ := by
      intro t
      rw [← integral_map (φ := fun g : ℝ × E => g + (t, 0)) (by fun_prop) hc.aestronglyMeasurable,
        hm, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
    have hE : ∀ t : ℝ, Integrable (fun g => Real.exp (t * g.1 - t ^ 2 / 2) * N g) μ := by
      intro t
      have h1 := (integrable_map_measure (f := fun g : ℝ × E => g + (t, 0)) hc.aestronglyMeasurable
        (by fun_prop)).2 (hsh (t, 0))
      rw [hm, integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
      simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using h1
    refine ⟨fun t => by unfold increment; rw [hid], ?_⟩
    have hsy : ∀ t : ℝ, ∫ g, N (g + (-t, 0)) ∂μ = ∫ g, N (g + (t, 0)) ∂μ := fun t => by
      simpa using sym hs hneg (t, 0)
    have key : ∀ t : ℝ, increment μ N (t, 0) / t ^ 2 = ∫ g, ((Real.exp (t * g.1 - t ^ 2 / 2)
        + Real.exp ((-t) * g.1 - (-t) ^ 2 / 2)) / 2 - 1) / t ^ 2 * N g ∂μ := by
      intro t
      have h : (fun g : ℝ × E => ((Real.exp (t * g.1 - t ^ 2 / 2)
          + Real.exp ((-t) * g.1 - (-t) ^ 2 / 2)) / 2 - 1) / t ^ 2 * N g)
          = fun g => (Real.exp (t * g.1 - t ^ 2 / 2) * N g / 2
            + Real.exp ((-t) * g.1 - (-t) ^ 2 / 2) * N g / 2 - N g) / t ^ 2 := by
        funext g; ring
      have a := (hE t).div_const 2
      have b := (hE (-t)).div_const 2
      have ab : Integrable (fun g => Real.exp (t * g.1 - t ^ 2 / 2) * N g / 2
          + Real.exp ((-t) * g.1 - (-t) ^ 2 / 2) * N g / 2) μ := a.add b
      rw [h, integral_div, integral_sub ab hI, integral_add a b, integral_div, integral_div,
        ← hid t, ← hid (-t), hsy]
      unfold increment
      ring
    rw [funext key, ← integral_div]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => 2 * Real.exp 2 *
      (Real.exp (2 * g.1 - 2 ^ 2 / 2) * N g + Real.exp ((-2) * g.1 - (-2) ^ 2 / 2) * N g)
      + N g / 2) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t => Continuous.aestronglyMeasurable (by fun_prop)
    · have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, |t| ≤ 1 := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
        simpa using ht
      filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
      refine ae_of_all _ fun g => ?_
      rw [norm_mul, Real.norm_of_nonneg (h0 g)]
      exact (mul_le_mul_of_nonneg_right (sb t g.1 ht ht0) (h0 g)).trans_eq (by ring)
    · exact (((hE 2).add (hE (-2))).const_mul (2 * Real.exp 2)).add (hI.div_const 2)
    · refine ae_of_all _ fun g => ?_
      convert (sl g.1).mul_const (N g) using 2
      ring
  · intro t K ht hK
    dsimp only
    have hlim : Tendsto (fun M : ℝ => ∫ p : ℝ × ℝ, ((max |p.1 + t| (M * |p.2|)
        + max |p.1 + -t| (M * |p.2|)) / 2 - max |p.1| (M * |p.2|))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) atTop
        (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => t) ?_ ?_
        (integrable_const _) ?_
      · exact Eventually.of_forall fun M => Continuous.aestronglyMeasurable (by fun_prop)
      · refine Eventually.of_forall fun M => ae_of_all _ fun p => ?_
        have a1 : |max |p.1 + t| (M * |p.2|) - max |p.1| (M * |p.2|)| ≤ t :=
          (abs_max_sub_max_le_abs _ _ _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans
            (by simp [abs_of_pos ht]))
        have a2 : |max |p.1 + -t| (M * |p.2|) - max |p.1| (M * |p.2|)| ≤ t :=
          (abs_max_sub_max_le_abs _ _ _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans
            (by simp [abs_of_pos ht]))
        rw [abs_le] at a1 a2
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      · have hw : ∀ᵐ w ∂(gaussianReal 0 1), w ≠ 0 :=
          (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (volume.ae_ne 0)
        filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := gaussianReal 0 1)
          (ν := gaussianReal 0 1)).ae hw] with p hp
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ((|p.1| + t) / |p.2|)] with M hM
        have h1 : |p.1| + t ≤ M * |p.2| := (div_le_iff₀ (abs_pos.2 hp)).1 hM
        have h2 : |p.1 + t| ≤ M * |p.2| := (abs_add_le _ _).trans (by rwa [abs_of_pos ht])
        have h3 : |p.1 + -t| ≤ M * |p.2| :=
          (abs_add_le _ _).trans (by rwa [abs_neg, abs_of_pos ht])
        have h4 : |p.1| ≤ M * |p.2| := by linarith
        simp only [max_eq_right h2, max_eq_right h3, max_eq_right h4]
        ring
    rw [integral_zero] at hlim
    have hf : Integrable (fun z : ℝ => (|z + t| + |z + -t|) / 2 - |z|) (gaussianReal 0 1) :=
      (((hid1.add (integrable_const t)).abs.add (hid1.add (integrable_const (-t))).abs).div_const
        2).sub hid1.abs
    have hD : 0 < ∫ g : ℝ × ℝ × ℝ, ((|g.1 + t| + |g.1 + -t|) / 2 - |g.1|)
        ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
      have hpos : 0 < gaussianReal 0 1 (Set.Ioo 0 t) := by
        refine pos_iff_ne_zero.2 fun h => ?_
        have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
        rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at this
        linarith
      refine (integral_pos_iff_support_of_nonneg (fun g => ?_) (hf.comp_fst _)).2 ?_
      · have := abs_add_le (g.1 + t) (g.1 + -t)
        rw [show g.1 + t + (g.1 + -t) = 2 * g.1 by ring, abs_mul, abs_two] at this
        show (0 : ℝ) ≤ (|g.1 + t| + |g.1 + -t|) / 2 - |g.1|
        linarith
      · refine lt_of_lt_of_le ?_ (measure_mono
          (show Set.Ioo 0 t ×ˢ (Set.univ : Set (ℝ × ℝ)) ⊆ _ from fun g hg => ?_))
        · rw [Measure.prod_prod, measure_univ, mul_one]; exact hpos
        · have h1 : 0 < g.1 := hg.1.1
          have h2 : g.1 < t := hg.1.2
          rw [Function.mem_support, abs_of_pos (by linarith : 0 < g.1 + t),
            abs_of_neg (by linarith : g.1 + -t < 0), abs_of_pos h1]
          exact ne_of_gt (by linarith)
    obtain ⟨M, hK1, hM⟩ := (((hlim.const_mul K).eventually_lt_const (by rw [mul_zero]; exact hD)).and
      (eventually_ge_atTop (1 : ℝ))).exists
    have hM0 : 0 ≤ M := by linarith
    obtain ⟨N, hNd⟩ : ∃ N : ℝ × ℝ × ℝ → ℝ, N = fun x => |x.1| + max |x.2.1| (M * |x.2.2|) :=
      ⟨_, rfl⟩
    have hN : IsNorm N := by
      subst hNd
      refine ⟨by fun_prop, fun x => by positivity, fun x => ?_, fun x y => ?_, fun a x => ?_⟩
      · dsimp only
        constructor
        · intro h
          have b := le_max_left |x.2.1| (M * |x.2.2|)
          have c := le_max_right |x.2.1| (M * |x.2.2|)
          have d : |x.2.2| ≤ M * |x.2.2| := le_mul_of_one_le_left (abs_nonneg _) hM
          have p := abs_nonneg x.1
          have q := abs_nonneg x.2.1
          have s := abs_nonneg x.2.2
          have h1 : |x.1| = 0 := by linarith
          have h2 : |x.2.1| = 0 := by linarith
          have h3 : |x.2.2| = 0 := by linarith
          exact Prod.ext (abs_eq_zero.1 h1) (Prod.ext (abs_eq_zero.1 h2) (abs_eq_zero.1 h3))
        · rintro rfl; simp
      · simp only [Prod.fst_add, Prod.snd_add]
        have h : max |x.2.1 + y.2.1| (M * |x.2.2 + y.2.2|)
            ≤ max |x.2.1| (M * |x.2.2|) + max |y.2.1| (M * |y.2.2|) := by
          refine max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
            (le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _)))
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hM0
        linarith [abs_add_le x.1 y.1]
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
        rw [mul_add, mul_max_of_nonneg _ _ (abs_nonneg a), mul_left_comm M]
    obtain ⟨hc, h0, -, hadd, hsm⟩ := id hN
    have hneg : ∀ x, N (-x) = N x := fun x => by simpa using hsm (-1) x
    have b0 : Integrable (fun p : ℝ × ℝ => max |p.1| (M * |p.2|))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (hid1.abs.comp_fst _).sup ((hid1.abs.comp_snd _).const_mul M)
    have hI : Integrable N
        ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
      rw [hNd]
      exact (hid1.abs.comp_fst _).add (b0.comp_snd _)
    have hS : MeasurePreserving (fun g : ℝ × ℝ × ℝ => -g)
        ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))
        ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
      hn.prod (hn.prod hn)
    have hsh := shi _ hc h0 hadd hI
    have e1 : increment ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) N
        (t, 0, 0) = ∫ g : ℝ × ℝ × ℝ, ((|g.1 + t| + |g.1 + -t|) / 2 - |g.1|)
        ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
      rw [sym2 hS hneg _ hI hsh]
      congr 1
      funext g
      simp only [hNd, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero, add_zero]
      ring
    have e2 : increment ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) N
        (0, t, 0) = ∫ p : ℝ × ℝ, ((max |p.1 + t| (M * |p.2|)
        + max |p.1 + -t| (M * |p.2|)) / 2 - max |p.1| (M * |p.2|))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [sym2 hS hneg _ hI hsh]
      have := integral_prod_mul (μ := gaussianReal 0 1)
        (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)) (fun _ => (1 : ℝ))
        (fun p : ℝ × ℝ => (max |p.1 + t| (M * |p.2|)
          + max |p.1 + -t| (M * |p.2|)) / 2 - max |p.1| (M * |p.2|))
      simp only [one_mul, integral_const, probReal_univ, one_smul] at this
      rw [← this]
      congr 1
      funext g
      simp only [hNd, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero, add_zero]
      ring
    refine ⟨N, hN, by simp [hNd, abs_of_pos ht], by simp [hNd, abs_of_pos ht, max_eq_left ht.le],
      by rw [e1]; exact hD, ?_, by rw [e1, e2]; exact hK1⟩
    rw [e2]
    refine integral_nonneg fun p => ?_
    refine sub_nonneg.2 (max_le ?_ ?_)
    · have := abs_add_le (p.1 + t) (p.1 + -t)
      rw [show p.1 + t + (p.1 + -t) = 2 * p.1 by ring, abs_mul, abs_two] at this
      linarith [le_max_left |p.1 + t| (M * |p.2|), le_max_left |p.1 + -t| (M * |p.2|)]
    · linarith [le_max_right |p.1 + t| (M * |p.2|), le_max_right |p.1 + -t| (M * |p.2|)]
