import OMAStatements.S_mo_450876
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

lemma gauss_rot (c s : ℝ) (h : c^2 + s^2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p => c * p.1 + s * p.2)
      = gaussianReal 0 1 := by
  have h1 : (fun p : ℝ × ℝ => c * p.1 + s * p.2)
      = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (c * ·) (s * ·) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  refine gaussianReal_conv_gaussianReal.trans ?_
  congr 1
  · ring
  · exact NNReal.eq (by simpa using h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450876.main) := by
  intro H
  have : PolishSpace (univ : Set ℝ) := isClosed_univ.polishSpace
  have hP : PolishSpace (↥(univ : Set ℝ) × ↥(univ : Set ℝ)) := inferInstance
  have hB := (inferInstance : BorelSpace (↥(univ : Set ℝ) × ↥(univ : Set ℝ))).measurable_eq
  have hD : IsClosed {z : ↥(univ : Set ℝ) × ↥(univ : Set ℝ) | z.1 = z.2} :=
    isClosed_eq continuous_fst continuous_snd
  have hg : ∀ k : ℕ, Continuous (fun z : ↥(univ : Set ℝ) × ↥(univ : Set ℝ) =>
      max 0 (1 - (k:ℝ) * |(z.1:ℝ) - (z.2:ℝ)|)) := fun k => by fun_prop
  obtain ⟨e, he, hev⟩ : ∃ e : ℝ → ↥(univ : Set ℝ), Measurable e ∧ ∀ x, (e x : ℝ) = x :=
    ⟨fun x => ⟨x, trivial⟩, measurable_id.subtype_mk, fun _ => rfl⟩
  obtain ⟨t, hle, hpol, hcl, hop⟩ := hD.isClopenable
  have hb : @BorelSpace (↥(univ : Set ℝ) × ↥(univ : Set ℝ)) t inferInstance :=
    ⟨hB.trans (borel_eq_borel_of_le hpol hP hle).symm⟩
  have := hb
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ↥(univ : Set ℝ) × ↥(univ : Set ℝ) → ℝ, ∀ k z,
      h k z = if z.1 = z.2 then 0 else max 0 (1 - (k:ℝ) * |(z.1:ℝ) - (z.2:ℝ)|) :=
    ⟨_, fun _ _ => rfl⟩
  have hc : ∀ k, Continuous (h k) := by
    intro k
    rw [funext (hh k)]
    refine Continuous.if (fun a ha => ?_) continuous_const (continuous_le_dom hle (hg k))
    have hco : IsClopen {z : ↥(univ : Set ℝ) × ↥(univ : Set ℝ) | z.1 = z.2} := ⟨hcl, hop⟩
    rw [hco.frontier_eq] at ha
    simp at ha
  have h01 : ∀ k z, h k z ∈ Icc (0:ℝ) 1 := by
    intro k z
    rw [hh]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (by positivity))⟩
  have hbd : ∀ k z, ‖h k z‖ ≤ 1 := fun k z => by
    rw [Real.norm_of_nonneg (h01 k z).1]
    exact (h01 k z).2
  have hmeas : ∀ k, Measurable (h k) := fun k => (hc k).measurable
  have hint : ∀ k (m : Measure (↥(univ : Set ℝ) × ↥(univ : Set ℝ))) [IsFiniteMeasure m],
      Integrable (h k) m := fun k m _ =>
    Integrable.of_bound (hmeas k).aestronglyMeasurable 1 (ae_of_all _ (hbd k))
  have hanti : ∀ z (a b : ℕ), a ≤ b → h b z ≤ h a z := by
    intro z a b hab
    rw [hh, hh]
    split_ifs
    · exact le_rfl
    · exact max_le_max le_rfl (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) (abs_nonneg _)) _)
  have hzero : ∀ z, Tendsto (fun k => h k z) atTop (𝓝 0) := by
    intro z
    refine tendsto_const_nhds.congr' ?_
    by_cases hz : z.1 = z.2
    · exact Eventually.of_forall fun k => by simp [hh, hz]
    · have hd : 0 < |(z.1:ℝ) - (z.2:ℝ)| :=
        abs_pos.2 (sub_ne_zero.2 fun e' => hz (Subtype.ext e'))
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |(z.1:ℝ) - (z.2:ℝ)|)
      filter_upwards [eventually_ge_atTop N] with k hk
      have := (div_lt_iff₀ hd).1 (hN.trans_le (Nat.cast_le.2 hk))
      show (0:ℝ) = h k z
      rw [hh, if_neg hz]
      exact (max_eq_left (by linarith)).symm
  obtain ⟨r, hr, ht⟩ : ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) :=
    ⟨fun j => 1/((j:ℝ)+1), fun j => Nat.one_div_pos_of_nat,
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  let q : ℕ → ℝ × ℝ → ↥(univ : Set ℝ) × ↥(univ : Set ℝ) := fun j p =>
    (e p.1, e ((1-(r j)^2)/(1+(r j)^2) * p.1 + 2*(r j)/(1+(r j)^2) * p.2))
  have hlin : ∀ j, Measurable fun p : ℝ × ℝ =>
      (1-(r j)^2)/(1+(r j)^2) * p.1 + 2*(r j)/(1+(r j)^2) * p.2 := fun j => by fun_prop
  have hq : ∀ j, Measurable (q j) := fun j =>
    (he.comp measurable_fst).prodMk (he.comp (hlin j))
  have hm : ∀ j, (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (q j)).map Prod.fst
        = (gaussianReal 0 1).map e ∧
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (q j)).map Prod.snd
        = (gaussianReal 0 1).map e := by
    intro j
    have hd : (1+(r j)^2) ≠ 0 := by positivity
    have hcs : ((1-(r j)^2)/(1+(r j)^2))^2 + (2*(r j)/(1+(r j)^2))^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hd)]
      ring
    constructor
    · rw [Measure.map_map measurable_fst (hq j)]
      change Measure.map (e ∘ Prod.fst) _ = _
      rw [← Measure.map_map he measurable_fst,
        (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).map_eq]
    · rw [Measure.map_map measurable_snd (hq j)]
      change Measure.map (e ∘ fun p : ℝ × ℝ =>
        (1-(r j)^2)/(1+(r j)^2) * p.1 + 2*(r j)/(1+(r j)^2) * p.2) _ = _
      rw [← Measure.map_map he (hlin j), gauss_rot _ _ hcs]
  have big : ∀ k, ∃ j, (1:ℝ)/2 <
      ∫ z, h k z ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map (q j)) := by
    intro k
    have lim : Tendsto (fun j => ∫ p, h k (q j p) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
        atTop (𝓝 (∫ _, (1:ℝ) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun j => ((hmeas k).comp (hq j)).aestronglyMeasurable) (integrable_const _)
        (fun j => ae_of_all _ fun p => hbd k _) ?_
      have := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
      filter_upwards [(measurePreserving_snd (μ := gaussianReal 0 1)
        (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae
        (Measure.ae_ne (gaussianReal 0 1) 0)] with p hp
      have hden : Tendsto (fun j => 1+(r j)^2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).add (ht.pow 2)
      have ha : Tendsto (fun j => (1-(r j)^2)/(1+(r j)^2)) atTop (𝓝 1) := by
        simpa [Pi.div_def] using
          ((tendsto_const_nhds (x := (1:ℝ))).sub (ht.pow 2)).div hden one_ne_zero
      have hb' : Tendsto (fun j => 2*(r j)/(1+(r j)^2)) atTop (𝓝 0) := by
        simpa [Pi.div_def] using
          ((tendsto_const_nhds (x := (2:ℝ))).mul ht).div hden one_ne_zero
      have hy : Tendsto (fun j => (1-(r j)^2)/(1+(r j)^2) * p.1 + 2*(r j)/(1+(r j)^2) * p.2)
          atTop (𝓝 p.1) := by
        simpa using (ha.mul_const p.1).add (hb'.mul_const p.2)
      have hne : ∀ᶠ j in atTop, p.2 - r j * p.1 ≠ 0 :=
        ((tendsto_const_nhds (x := p.2)).sub (ht.mul_const p.1)).eventually_ne
          (by simpa using hp)
      have hl := (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := (1:ℝ))).sub
        (((tendsto_const_nhds (x := p.1)).sub hy).abs.const_mul (k:ℝ)))
      rw [sub_self p.1, abs_zero, mul_zero, sub_zero, max_eq_right (zero_le_one' ℝ)] at hl
      refine hl.congr' ?_
      filter_upwards [hne] with j hj
      have hq1 : ((q j p).1 : ℝ) = p.1 := hev _
      have hq2 : ((q j p).2 : ℝ)
          = (1-(r j)^2)/(1+(r j)^2) * p.1 + 2*(r j)/(1+(r j)^2) * p.2 := hev _
      have hne' : (q j p).1 ≠ (q j p).2 := by
        intro heq
        have h1 := congrArg Subtype.val heq
        rw [hq1, hq2] at h1
        have h2 : ((1-(r j)^2)/(1+(r j)^2) * p.1 + 2*(r j)/(1+(r j)^2) * p.2) - p.1
            = 2*(r j)/(1+(r j)^2) * (p.2 - r j * p.1) := by
          have : (1+(r j)^2) ≠ 0 := by positivity
          field_simp <;> ring
        rw [← h1, sub_self] at h2
        exact mul_ne_zero (div_ne_zero (mul_pos two_pos (hr j)).ne'
          (by positivity : (0:ℝ) < 1+(r j)^2).ne') hj h2.symm
      simp only [hh k (q j p), if_neg hne', hq1, hq2]
    have e1 : ∫ _, (1:ℝ) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 := by simp
    rw [e1] at lim
    obtain ⟨j, hj⟩ := (lim.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)).exists
    refine ⟨j, ?_⟩
    rw [integral_map (hq j).aemeasurable (hmeas k).aestronglyMeasurable]
    exact hj
  let μ : ProbabilityMeasure ↥(univ : Set ℝ) :=
    ⟨(gaussianReal 0 1).map e, Measure.isProbabilityMeasure_map he.aemeasurable⟩
  obtain ⟨K, hK, hU⟩ := H univ univ isClosed_univ isClosed_univ t le_rfl hpol hb μ μ
  have hF : ∀ k, Continuous fun P : ProbabilityMeasure (↥(univ : Set ℝ) × ↥(univ : Set ℝ)) =>
      ∫ z, h k z ∂(P : Measure (↥(univ : Set ℝ) × ↥(univ : Set ℝ))) := by
    intro k
    refine continuous_iff_continuousAt.2 fun P => ?_
    have hid : Tendsto (fun Q : ProbabilityMeasure (↥(univ : Set ℝ) × ↥(univ : Set ℝ)) => Q)
        (𝓝 P) (𝓝 P) := tendsto_id
    have hw' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hid
      (BoundedContinuousFunction.ofNormedAddCommGroup (h k) (hc k) 1 (hbd k))
    exact hw'
  have dini : ∀ n, ∃ k, K n ⊆ {P : ProbabilityMeasure (↥(univ : Set ℝ) × ↥(univ : Set ℝ)) |
      ∫ z, h k z ∂(P : Measure (↥(univ : Set ℝ) × ↥(univ : Set ℝ))) < ((1:ℝ)/2)^(n+2)} := by
    intro n
    have hmono : Monotone fun k =>
        {P : ProbabilityMeasure (↥(univ : Set ℝ) × ↥(univ : Set ℝ)) |
          ∫ z, h k z ∂(P : Measure (↥(univ : Set ℝ) × ↥(univ : Set ℝ))) < ((1:ℝ)/2)^(n+2)} := by
      intro a b hab P hP'
      have := integral_mono (μ := (P : Measure (↥(univ : Set ℝ) × ↥(univ : Set ℝ))))
        (hint b _) (hint a _) (fun z => hanti z a b hab)
      exact this.trans_lt hP'
    refine (hK n).elim_directed_cover _ (fun k => isOpen_lt (hF k) continuous_const)
      (fun P _ => ?_) hmono.directed_le
    have lim := tendsto_integral_of_dominated_convergence
      (μ := (P : Measure (↥(univ : Set ℝ) × ↥(univ : Set ℝ)))) (fun _ => (1:ℝ))
      (fun k => (hmeas k).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (hbd k)) (ae_of_all _ hzero)
    rw [integral_zero] at lim
    obtain ⟨k, hk⟩ := (lim.eventually_lt_const
      (show (0:ℝ) < ((1:ℝ)/2)^(n+2) by positivity)).exists
    exact mem_iUnion.2 ⟨k, hk⟩
  choose k hk using dini
  choose j hj using fun n => big (k n)
  have hQ : ∀ j, IsProbabilityMeasure
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (q j)) :=
    fun j => Measure.isProbabilityMeasure_map (hq j).aemeasurable
  have hw : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞)^(n+1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.mul_inv_cancel] <;> norm_num
  let M : Measure (↥(univ : Set ℝ) × ↥(univ : Set ℝ)) := Measure.sum fun n =>
    (2⁻¹ : ℝ≥0∞)^(n+1) • ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (q (j n))
  have hM : IsProbabilityMeasure M := ⟨by
    simp only [M]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, hw]⟩
  have marg : ∀ g : ↥(univ : Set ℝ) × ↥(univ : Set ℝ) → ↥(univ : Set ℝ), Measurable g →
      (∀ j, (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (q j)).map g
        = (gaussianReal 0 1).map e) → M.map g = (gaussianReal 0 1).map e := by
    intro g hgm hgq
    ext A hA
    have hterm : ∀ n, ((2⁻¹ : ℝ≥0∞)^(n+1) •
          ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (q (j n))) (g ⁻¹' A)
        = (2⁻¹ : ℝ≥0∞)^(n+1) * ((gaussianReal 0 1).map e) A := by
      intro n
      rw [Measure.smul_apply, smul_eq_mul, ← Measure.map_apply hgm hA, hgq]
    simp only [M]
    rw [Measure.map_apply hgm hA, Measure.sum_apply _ (hgm hA)]
    simp only [hterm]
    rw [ENNReal.tsum_mul_right, hw, one_mul]
  let P : ProbabilityMeasure (↥(univ : Set ℝ) × ↥(univ : Set ℝ)) := ⟨M, hM⟩
  have hPm : P ∈ OMA.S_mo_450876.couplings μ μ :=
    And.intro (marg Prod.fst measurable_fst fun j => (hm j).1)
      (marg Prod.snd measurable_snd fun j => (hm j).2)
  rw [hU] at hPm
  obtain ⟨n, hn⟩ := mem_iUnion.1 hPm
  have h1 : ∫ z, h (k n) z ∂M < ((1:ℝ)/2)^(n+2) := hk n hn
  have h2 : ∫ z, h (k n) z ∂((2⁻¹ : ℝ≥0∞)^(n+1) •
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (q (j n))) ≤ ∫ z, h (k n) z ∂M :=
    integral_mono_measure (Measure.le_sum (fun n => (2⁻¹ : ℝ≥0∞)^(n+1) •
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (q (j n))) n)
      (ae_of_all _ fun z => (h01 (k n) z).1) (hint (k n) M)
  have e2 : ((2⁻¹ : ℝ≥0∞)^(n+1)).toReal = ((1:ℝ)/2)^(n+1) := by simp
  rw [integral_smul_measure, e2, smul_eq_mul] at h2
  have h3 := mul_lt_mul_of_pos_left (hj n) (show (0:ℝ) < ((1:ℝ)/2)^(n+1) by positivity)
  rw [← pow_succ] at h3
  exact lt_irrefl _ ((h3.trans_le h2).trans h1)
