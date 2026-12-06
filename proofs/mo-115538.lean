import OMAStatements.S_mo_115538

/-!
# Proof of MathOverflow 115538: Differentiation Under Regular Conditional Expectation

For jointly measurable `H, D : ℝ × Ω → E` with `HasDerivAt (H · ω) (D t ω) t` and an
integrable envelope `‖H (t, ω)‖ ≤ M ω` and `‖D (t, ω)‖ ≤ M ω`:
1. Both `F ω t` and `G ω t` represent `P[H (t, ·) | m]` and `P[D (t, ·) | m]` a.e. via
   `condExp_ae_eq_integral_condExpKernel`.
2. By `Integrable.condExpKernel_ae`, `M` is integrable w.r.t. `condExpKernel P m ω` for `P`-a.e.
   `ω`, so `hasDerivAt_integral_of_dominated_loc_of_deriv_le` yields `HasDerivAt (F ω) (G ω t) t`
   simultaneously for all `t : ℝ`.
3. For an `m`-measurable `u : Ω → ℝ`, `StronglyMeasurable.integral_kernel_prod_left` shows that
   `(ω, t) ↦ G ω t` is `m × borel ℝ`-strongly measurable, and identifying
   `(P.map DomΩ.mk) ⊗ₘ domKernel P s = P.map (fun ω => (DomΩ.mk ω, ω))` via `setIntegral_condExp`
   and `Measure.integral_compProd` establishes `G ω (u ω) =ᵐ[P] P[D (u ω, ω) | m]`.
-/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

private structure SubMS (Ω : Type) where
  ms : MeasurableSpace Ω

private structure DomΩ {Ω : Type} (s : SubMS Ω) where
  val : Ω

private instance {Ω : Type} (s : SubMS Ω) : MeasurableSpace (DomΩ s) :=
  MeasurableSpace.comap DomΩ.val s.ms

private lemma domMeasurable_val {Ω : Type} (s : SubMS Ω) :
    Measurable[inferInstance, s.ms] (DomΩ.val : DomΩ s → Ω) :=
  fun _ ht => ⟨_, ht, rfl⟩

private lemma domMeasurable_mk {Ω : Type} (s : SubMS Ω) :
    Measurable[s.ms, inferInstance] (fun ω : Ω => (⟨ω⟩ : DomΩ s)) := by
  intro t ht
  rcases ht with ⟨u, hu, rfl⟩
  exact hu

private noncomputable def domKernel {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : SubMS Ω) :
    Kernel (DomΩ s) Ω :=
  @Kernel.comap Ω Ω s.ms mΩ (DomΩ s) inferInstance
    (condExpKernel P s.ms) (DomΩ.val : DomΩ s → Ω) (domMeasurable_val s)

private instance domKernel_isMarkov {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : SubMS Ω) :
    IsMarkovKernel (domKernel P s) := by
  dsimp [domKernel]
  exact @Kernel.IsMarkovKernel.comap Ω Ω s.ms mΩ (DomΩ s) inferInstance
    (DomΩ.val : DomΩ s → Ω) (condExpKernel P s.ms) _ (domMeasurable_val s)

private lemma domKernel_apply {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : SubMS Ω) (d : DomΩ s) :
    domKernel P s d = condExpKernel P s.ms d.val := rfl

private lemma domKernel_compProd_eq_map_diag {Ω : Type} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {s : SubMS Ω} (hs : s.ms ≤ mΩ) :
    let π : Ω → DomΩ s := fun ω => ⟨ω⟩
    (P.map π) ⊗ₘ (domKernel P s) = P.map (fun ω => (π ω, ω)) := by
  intro π
  have hπ_m : Measurable[s.ms, inferInstance] π := domMeasurable_mk s
  have hπ : Measurable π := hπ_m.mono hs le_rfl
  have hPπ : IsProbabilityMeasure (P.map π) := Measure.isProbabilityMeasure_map hπ.aemeasurable
  have hdiag : Measurable (fun ω : Ω => (π ω, ω)) := hπ.prodMk measurable_id
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply hdiag (hA.prod hB)]
  have hpre : (fun ω : Ω => (π ω, ω)) ⁻¹' (A ×ˢ B) = (π ⁻¹' A) ∩ B := by
    ext ω; rfl
  rw [hpre]
  let A' : Set Ω := π ⁻¹' A
  have hA' : MeasurableSet[s.ms] A' := hπ_m hA
  have hA'mΩ : MeasurableSet A' := hs A' hA'
  have hmap_P : ∫⁻ d in A, (domKernel P s d) B ∂(P.map π) =
      ∫⁻ ω in A', (condExpKernel P s.ms ω) B ∂P := by
    have hmeasB : Measurable (fun d : DomΩ s => (domKernel P s d) B) :=
      Kernel.measurable_coe (domKernel P s) hB
    rw [setLIntegral_map hA hmeasB hπ]
    rfl
  rw [hmap_P]
  let f : Ω → ℝ := B.indicator (fun _ => (1 : ℝ))
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator hB
  have hce : P[f | s.ms] =ᵐ[P] fun ω => ∫ y, f y ∂(condExpKernel P s.ms ω) :=
    condExp_ae_eq_integral_condExpKernel hs hf_int
  have hset1 : ∫ ω in A', (condExpKernel P s.ms ω).real B ∂P =
      ∫ ω in A', P[f | s.ms] ω ∂P := by
    refine setIntegral_congr_ae hA'mΩ ?_
    filter_upwards [hce] with ω hω _
    rw [hω]
    simp only [f, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hset2 : ∫ ω in A', P[f | s.ms] ω ∂P = ∫ ω in A', f ω ∂P :=
    setIntegral_condExp hs hf_int hA'
  have hset3 : ∫ ω in A', f ω ∂P = P.real (A' ∩ B) := by
    simp only [f, setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hreal : ∫ ω in A', (condExpKernel P s.ms ω).real B ∂P = P.real (A' ∩ B) := by
    rw [hset1, hset2, hset3]
  have hmeas_fn : Measurable[s.ms] (fun ω => (condExpKernel P s.ms ω) B) :=
    Kernel.measurable_coe (condExpKernel P s.ms) hB
  have hlint_eq : ∫⁻ ω in A', (condExpKernel P s.ms ω) B ∂P =
      ENNReal.ofReal (∫ ω in A', (condExpKernel P s.ms ω).real B ∂P) := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · have hfin : ∫⁻ ω in A', ENNReal.ofReal ((condExpKernel P s.ms ω).real B) ∂P =
          ∫⁻ ω in A', (condExpKernel P s.ms ω) B ∂P := by
        refine setLIntegral_congr_fun hA'mΩ fun ω _ => ?_
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hfin]
      refine (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (measure_ne_top P Set.univ) ?_)).symm
      calc
        ∫⁻ ω in A', (condExpKernel P s.ms ω) B ∂P
            ≤ ∫⁻ ω, (condExpKernel P s.ms ω) B ∂P := setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ ω, 1 ∂P :=
          lintegral_mono fun ω => (measure_mono (Set.subset_univ B)).trans (by simp)
        _ = P Set.univ := by simp
    · exact Filter.Eventually.of_forall fun ω => ENNReal.toReal_nonneg
    · exact ((hmeas_fn.ennreal_toReal.mono hs le_rfl).aestronglyMeasurable).restrict
  rw [hlint_eq, hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]

private lemma stronglyMeasurable_condExpKernel_uncurry
    {Ω E : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : SubMS Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (D : ℝ × Ω → E) (hD_meas : Measurable D) :
    StronglyMeasurable (fun p : DomΩ s × ℝ => ∫ y, D (p.2, y) ∂(domKernel P s p.1)) := by
  let κProd : Kernel (DomΩ s × ℝ) Ω := Kernel.comap (domKernel P s) Prod.fst measurable_fst
  have : IsMarkovKernel κProd := Kernel.IsMarkovKernel.comap (domKernel P s) measurable_fst
  have hD_sm : StronglyMeasurable (fun p : Ω × (DomΩ s × ℝ) => D (p.2.2, p.1)) :=
    (hD_meas.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).stronglyMeasurable
  exact StronglyMeasurable.integral_kernel_prod_left (κ := κProd) (f := fun y p => D (p.2, y)) hD_sm

theorem OMA.solution : type_of% @OMA.S_mo_115538.main := by
  intro Ω E mΩ _ _ _ _ _ _ _ _ P _ m hm H D M hH_meas hD_meas hM_int hDeriv hBound F G
  classical
  letI : MeasurableSpace Ω := mΩ
  have hM_nonneg : ∀ ω, 0 ≤ M ω := fun ω =>
    (norm_nonneg (H (0, ω))).trans (hBound 0 ω).1
  have hH_int : ∀ t : ℝ, Integrable (fun ω => H (t, ω)) P := fun t => by
    refine hM_int.mono'
      ((hH_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => (hBound t ω).1)
  have hD_int : ∀ t : ℝ, Integrable (fun ω => D (t, ω)) P := fun t => by
    refine hM_int.mono'
      ((hD_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => (hBound t ω).2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact (condExp_ae_eq_integral_condExpKernel hm (hH_int t)).symm
  · intro t
    exact (condExp_ae_eq_integral_condExpKernel hm (hD_int t)).symm
  · have hM_ker : ∀ᵐ ω ∂P, Integrable M (condExpKernel P m ω) :=
      hM_int.condExpKernel_ae
    filter_upwards [hM_ker] with ω hMω t
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := condExpKernel P m ω)
      (F := fun s y => H (s, y))
      (F' := fun s y => D (s, y))
      (x₀ := t) (s := Metric.ball t 1) (bound := M)
      (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall fun s =>
        (hH_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable)
      (hMω.mono'
        ((hH_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => (hBound t y).1))
      ((hD_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y s _ => (hBound s y).2)
      hMω
      (Filter.Eventually.of_forall fun y s _ => hDeriv s y)
    exact hres.2
  · intro u hu_meas
    let sub : SubMS Ω := ⟨m⟩
    have hsub : sub.ms ≤ mΩ := hm
    have hu_meas' : Measurable[m] u := by
      convert hu_meas
    let f : Ω → E := fun ω => D (u ω, ω)
    have hf_meas : Measurable f :=
      hD_meas.comp ((hu_meas'.mono hm le_rfl).prodMk measurable_id)
    have hf_int : Integrable f P :=
      hM_int.mono' hf_meas.stronglyMeasurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => (hBound (u ω) ω).2)
    have hG_joint_sm := stronglyMeasurable_condExpKernel_uncurry P sub D hD_meas
    let π : Ω → DomΩ sub := fun ω => ⟨ω⟩
    have hπ_m : Measurable[m, inferInstance] π := domMeasurable_mk sub
    have hπ : Measurable π := hπ_m.mono hm le_rfl
    have hmap_u : Measurable[m, inferInstance] (fun ω => (π ω, u ω)) :=
      hπ_m.prodMk hu_meas'
    have hg_sm : StronglyMeasurable[m] (fun ω => G ω (u ω)) := by
      simpa only [Function.comp_def, G, domKernel_apply, π] using
        hG_joint_sm.comp_measurable hmap_u
    have hG_bound_ae : ∀ᵐ ω ∂P, ‖G ω (u ω)‖ ≤ ∫ y, M y ∂(condExpKernel P m ω) := by
      filter_upwards [hM_int.condExpKernel_ae] with ω hMω
      calc
        ‖∫ y, D (u ω, y) ∂(condExpKernel P m ω)‖
            ≤ ∫ y, ‖D (u ω, y)‖ ∂(condExpKernel P m ω) := norm_integral_le_integral_norm _
        _ ≤ ∫ y, M y ∂(condExpKernel P m ω) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
            hMω (Filter.Eventually.of_forall fun y => (hBound (u ω) y).2)
    have hM_cond_int : Integrable (fun ω => ∫ y, M y ∂(condExpKernel P m ω)) P :=
      integrable_condExp.congr (condExp_ae_eq_integral_condExpKernel hm hM_int)
    have hg_int : Integrable (fun ω => G ω (u ω)) P :=
      hM_cond_int.mono' (hg_sm.mono hm).aestronglyMeasurable hG_bound_ae
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
      (fun s _ _ => hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable
    intro s hs _
    have hs_mΩ : MeasurableSet s := hm s hs
    let Φ : DomΩ sub × Ω → E := fun p => if p.1.val ∈ s then D (u p.1.val, p.2) else 0
    have hval : Measurable[inferInstance, m] (DomΩ.val : DomΩ sub → Ω) := domMeasurable_val sub
    have hu_dom : Measurable (fun d : DomΩ sub => u d.val) := hu_meas'.comp hval
    have hΦ_meas : Measurable Φ := by
      refine Measurable.ite (measurable_fst (hval hs)) ?_ measurable_const
      exact hD_meas.comp ((hu_dom.comp measurable_fst).prodMk measurable_snd)
    have hcomp_eq : (P.map π) ⊗ₘ (domKernel P sub) = P.map (fun ω => (π ω, ω)) :=
      domKernel_compProd_eq_map_diag P hsub
    have hdiag_meas : Measurable (fun ω => (π ω, ω)) :=
      hπ.prodMk measurable_id
    have hΦ_int_diag : Integrable (fun ω => Φ (π ω, ω)) P := by
      have hmeas : Measurable (fun ω => Φ (π ω, ω)) := hΦ_meas.comp hdiag_meas
      refine hM_int.mono' hmeas.stronglyMeasurable.aestronglyMeasurable ?_
      filter_upwards with ω
      by_cases hω : ω ∈ s
      · simp only [Φ, π, if_pos hω]; exact (hBound (u ω) ω).2
      · simp only [Φ, π, if_neg hω, norm_zero]; exact hM_nonneg ω
    have hΦ_int_map : Integrable Φ (P.map (fun ω => (π ω, ω))) :=
      (integrable_map_measure hΦ_meas.stronglyMeasurable.aestronglyMeasurable
        hdiag_meas.aemeasurable).2 hΦ_int_diag
    have hΦ_int_compProd : Integrable Φ ((P.map π) ⊗ₘ (domKernel P sub)) := by
      rwa [hcomp_eq]
    have hPπ : IsProbabilityMeasure (P.map π) := Measure.isProbabilityMeasure_map hπ.aemeasurable
    have hL1 : ∫ ω in s, G ω (u ω) ∂P =
        ∫ d, (∫ y, Φ (d, y) ∂(domKernel P sub d)) ∂(P.map π) := by
      have h_eq : (fun d : DomΩ sub => s.indicator (fun ω => G ω (u ω)) d.val) =
          fun d => ∫ y, Φ (d, y) ∂(domKernel P sub d) := by
        ext d
        by_cases hd : d.val ∈ s
        · simp [Φ, hd, G, domKernel_apply, sub, Set.indicator_of_mem]
        · simp [Φ, hd, Set.indicator_of_notMem]
      have hsm_ind : StronglyMeasurable (fun d : DomΩ sub => s.indicator (fun ω => G ω (u ω)) d.val) :=
        (hg_sm.indicator hs).comp_measurable hval
      have hmap_int : ∫ d : DomΩ sub, s.indicator (fun ω => G ω (u ω)) d.val ∂(P.map π) =
          ∫ ω : Ω, s.indicator (fun ω => G ω (u ω)) ω ∂P :=
        integral_map hπ.aemeasurable hsm_ind.aestronglyMeasurable
      rw [← integral_indicator hs_mΩ, ← hmap_int, h_eq]
    have hL2 : ∫ p, Φ p ∂((P.map π) ⊗ₘ (domKernel P sub)) =
        ∫ d, (∫ y, Φ (d, y) ∂(domKernel P sub d)) ∂(P.map π) :=
      Measure.integral_compProd hΦ_int_compProd
    have hL3 : ∫ p, Φ p ∂(P.map (fun ω => (π ω, ω))) =
        ∫ ω, Φ (π ω, ω) ∂P :=
      integral_map hdiag_meas.aemeasurable hΦ_meas.stronglyMeasurable.aestronglyMeasurable
    have hL4 : ∫ ω, Φ (π ω, ω) ∂P = ∫ ω in s, D (u ω, ω) ∂P := by
      rw [← integral_indicator hs_mΩ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ s <;> simp [Φ, π, hω]
    rw [hL1, ← hL2, hcomp_eq, hL3, hL4]
