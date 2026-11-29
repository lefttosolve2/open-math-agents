import OMAStatements.S_mo_330311

open Cardinal Filter Set Metric TopologicalSpace OMA.S_mo_330311
open scoped NNReal ENNReal Topology

private theorem realCover (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] [Nontrivial E] : covering ℝ E := by
  classical
  constructor
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    obtain ⟨L, _, hL⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    refine ⟨L, ?_, fun y => ⟨L y, rfl⟩⟩
    intro h
    rw [h, zero_apply] at hL
    exact hx (norm_eq_zero.mp hL.symm)
  · intro ι L c hL cover
    have : Nonempty ι := ⟨(cover 0).choose⟩
    obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq (α := E)
    let coeff : ℕ → E
      | 0 => 0
      | n + 1 => ((1 + ‖v n‖)⁻¹ : ℝ) • v n
    have hcoeff (n : ℕ) : ‖coeff n‖ ≤ 1 := by
      cases n with
      | zero => simp [coeff]
      | succ n =>
        have hp : 0 < 1 + ‖v n‖ := by positivity
        simp only [coeff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
        rw [inv_mul_eq_div, div_le_one hp]
        linarith
    let p : FormalMultilinearSeries ℝ ℝ E :=
      fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (coeff n)
    have hrad : 1 ≤ p.radius := by
      simpa using p.le_radius_of_bound 1 (r := 1)
        (fun n => by simpa [p, ContinuousMultilinearMap.norm_mkPiRing] using hcoeff n)
    have hp := p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)
    let U : Set ℝ := Ioo (-1) 1
    have h0 : (0 : ℝ) ∈ U := by norm_num [U]
    have hUB : U ⊆ Metric.eball (0 : ℝ) p.radius := by
      have he : U = Metric.eball (0 : ℝ) (1 : ℝ≥0∞) := by
        rw [show (1 : ℝ≥0∞) = (↑(1 : ℝ≥0) : ℝ≥0∞) by simp, Metric.eball_coe]
        ext x
        simp [U, Metric.mem_ball, abs_lt]
      rw [he]
      exact Metric.eball_subset_eball hrad
    let Z : ι → Set ℝ := fun i => {t | t ∈ U ∧ L i (p.sum t) = c i}
    have hcount (i : ι) : (Z i).Countable := by
      have hpow := (L i).comp_hasFPowerSeriesOnBall hp
      have han : AnalyticOnNhd ℝ (L i ∘ p.sum) U := hpow.analyticOnNhd.mono hUB
      have hc : AnalyticOnNhd ℝ (fun _ => c i) U := fun _ _ => analyticAt_const
      have hnon : ¬ Set.EqOn (L i ∘ p.sum) (fun _ => c i) U := by
        intro he
        have hu0 : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ U := isOpen_Ioo.mem_nhds h0
        have he0 : (L i ∘ p.sum) =ᶠ[𝓝 (0 : ℝ)] fun _ => c i :=
          hu0.mono fun x hx => he hx
        have hecoeff := hpow.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
          hasFPowerSeriesAt_const he0
        have hz (n : ℕ) : L i (v n) = 0 := by
          have hn := congrArg
            (fun s : FormalMultilinearSeries ℝ ℝ ℝ => s (n + 1) (fun _ => 1)) hecoeff
          have h' : ((1 + ‖v n‖)⁻¹ : ℝ) * L i (v n) = 0 := by
            have hnc : L i (p (n + 1) (fun _ => 1)) = 0 := by
              exact hn
            simpa [p, coeff, ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul] using hnc
          exact (mul_eq_zero.mp h').resolve_left (by positivity)
        apply hL i
        ext x
        exact hv.induction_on x (isClosed_eq (L i).continuous continuous_const) hz
      apply (isLindelof_iff_isLindelof_univ.mpr isLindelof_univ).countable_of_isDiscrete
      rw [isDiscrete_iff_nhdsNE]
      intro x hx
      apply disjoint_iff.mp
      rw [disjoint_principal_right]
      have hxU : x ∈ U := hx.1
      have hxne := ((han x hxU).eventually_eq_or_eventually_ne analyticAt_const).resolve_left
        (fun h => hnon (han.eqOn_of_preconnected_of_eventuallyEq hc isPreconnected_Ioo hxU h))
      filter_upwards [hxne] with y hy
      exact fun hyZ => hy hyZ.2
    have hUcover : U ⊆ ⋃ i, Z i := by
      intro t ht
      obtain ⟨i, hi⟩ := cover (p.sum t)
      exact mem_iUnion.mpr ⟨i, ht, hi⟩
    have hUc : Cardinal.mk U = 𝔠 := mk_Ioo_real (by norm_num)
    have hlo : 𝔠 ≤ Cardinal.mk ι * ℵ₀ := by
      calc
        𝔠 = Cardinal.mk U := hUc.symm
        _ ≤ Cardinal.mk (⋃ i, Z i) := mk_le_mk_of_subset hUcover
        _ ≤ Cardinal.mk ι * ⨆ i, Cardinal.mk (Z i) := mk_iUnion_le Z
        _ ≤ Cardinal.mk ι * ℵ₀ := by
          have hs : (⨆ i, Cardinal.mk (Z i)) ≤ ℵ₀ := ciSup_le fun i =>
            le_aleph0_iff_set_countable.mpr (hcount i)
          exact mul_le_mul_right hs (Cardinal.mk ι)
    by_contra! hi
    exact (not_lt_of_ge hlo) (Cardinal.mul_lt_of_lt aleph0_le_continuum hi aleph0_lt_continuum)

theorem OMA.solution : type_of% @OMA.S_mo_330311.main := by
  refine ⟨realCover, ?_⟩
  intro E _ _ _ _ _
  constructor
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    obtain ⟨L, _, hL⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
    refine ⟨L, ?_, fun y => ⟨L y, rfl⟩⟩
    intro h
    rw [h, zero_apply] at hL
    exact hx (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hL.symm))
  · intro ι L c hL hcover
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    have : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
    let R : ι → E →L[ℝ] ℝ := fun i =>
      Complex.reCLM.comp ((L i).restrictScalars ℝ)
    have hn (i : ι) : R i ≠ 0 := by
      intro he
      have hr (x : E) : (L i x).re = 0 := by
        have h := congrArg (fun T : E →L[ℝ] ℝ => T x) he
        exact h
      apply hL i
      ext x
      apply Complex.ext
      · exact hr x
      · have hi := hr (Complex.I • x)
        rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at hi
        change (L i x).im = 0
        linarith
    exact (realCover E).2 ι R (fun i => (c i).re) hn fun x => by
      obtain ⟨i, hi⟩ := hcover x
      exact ⟨i, congrArg Complex.re hi⟩
