import OMAStatements.S_mo_495234

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.P_mo_495234

open OMA.S_mo_495234

private noncomputable def mobiusFun (z : UnitCircle) : ℂ :=
  ((1 - 2 * Complex.I) * z.1 - 1) / (-z.1 + (1 + 2 * Complex.I))

private noncomputable def mobiusInvFun (w : UnitCircle) : ℂ :=
  ((1 + 2 * Complex.I) * w.1 + 1) / (w.1 + (1 - 2 * Complex.I))

private lemma norm_one_add_two_I : ‖(1 : ℂ) + 2 * Complex.I‖ = Real.sqrt 5 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private lemma norm_one_sub_two_I : ‖(1 : ℂ) - 2 * Complex.I‖ = Real.sqrt 5 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private lemma denom_mobius_ne_zero (z : UnitCircle) : -z.1 + (1 + 2 * Complex.I) ≠ 0 := by
  intro h
  have h1 : z.1 = 1 + 2 * Complex.I := by linear_combination -h
  have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  rw [h1, norm_one_add_two_I] at hz
  have : (5 : ℝ) = 1 := by
    have := congr_arg (fun x : ℝ => x ^ 2) hz
    norm_num at this
  norm_num at this

private lemma denom_mobiusInv_ne_zero (w : UnitCircle) : w.1 + (1 - 2 * Complex.I) ≠ 0 := by
  intro h
  have h1 : w.1 = -(1 - 2 * Complex.I) := eq_neg_of_add_eq_zero_left h
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  rw [h1, norm_neg, norm_one_sub_two_I] at hw
  have : (5 : ℝ) = 1 := by
    have := congr_arg (fun x : ℝ => x ^ 2) hw
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at this
  norm_num at this

private lemma mem_unitCircle_mobius (z : UnitCircle) : mobiusFun z ∈ UnitCircle := by
  rw [mem_sphere_zero_iff_norm, mobiusFun, norm_div]
  have hz : z.1 * starRingEnd ℂ z.1 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.2]
    norm_num
  have hnum : ‖(1 - 2 * Complex.I) * z.1 - 1‖ = ‖-z.1 + (1 + 2 * Complex.I)‖ := by
    have hconj : -z.1 + (1 + 2 * Complex.I) =
        z.1 * starRingEnd ℂ ((1 - 2 * Complex.I) * z.1 - 1) := by
      simp only [map_sub, map_mul, map_one, map_ofNat, Complex.conj_I]
      linear_combination -(1 + 2 * Complex.I) * hz
    rw [hconj, norm_mul, mem_sphere_zero_iff_norm.mp z.2, one_mul, Complex.norm_conj]
  rw [hnum, div_self]
  exact norm_ne_zero_iff.mpr (denom_mobius_ne_zero z)

private lemma mem_unitCircle_mobiusInv (w : UnitCircle) : mobiusInvFun w ∈ UnitCircle := by
  rw [mem_sphere_zero_iff_norm, mobiusInvFun, norm_div]
  have hw : w.1 * starRingEnd ℂ w.1 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp w.2]
    norm_num
  have hnum : ‖(1 + 2 * Complex.I) * w.1 + 1‖ = ‖w.1 + (1 - 2 * Complex.I)‖ := by
    have hconj : w.1 + (1 - 2 * Complex.I) =
        w.1 * starRingEnd ℂ ((1 + 2 * Complex.I) * w.1 + 1) := by
      simp only [map_add, map_mul, map_one, map_ofNat, Complex.conj_I]
      linear_combination -(1 - 2 * Complex.I) * hw
    rw [hconj, norm_mul, mem_sphere_zero_iff_norm.mp w.2, one_mul, Complex.norm_conj]
  rw [hnum, div_self]
  exact norm_ne_zero_iff.mpr (denom_mobiusInv_ne_zero w)

private noncomputable def mobiusHomeo : UnitCircle ≃ₜ UnitCircle where
  toFun z := ⟨mobiusFun z, mem_unitCircle_mobius z⟩
  invFun w := ⟨mobiusInvFun w, mem_unitCircle_mobiusInv w⟩
  left_inv z := by
    ext
    simp only [mobiusFun, mobiusInvFun]
    have hd1 := denom_mobius_ne_zero z
    have hd2 : ((1 - 2 * Complex.I) * z.1 - 1) / (-z.1 + (1 + 2 * Complex.I)) +
        (1 - 2 * Complex.I) ≠ 0 :=
      denom_mobiusInv_ne_zero ⟨mobiusFun z, mem_unitCircle_mobius z⟩
    rw [div_eq_iff hd2]
    field_simp [hd1]
    ring_nf
  right_inv w := by
    ext
    simp only [mobiusFun, mobiusInvFun]
    have hd1 := denom_mobiusInv_ne_zero w
    have hd2 : -(((1 + 2 * Complex.I) * w.1 + 1) / (w.1 + (1 - 2 * Complex.I))) +
        (1 + 2 * Complex.I) ≠ 0 :=
      denom_mobius_ne_zero ⟨mobiusInvFun w, mem_unitCircle_mobiusInv w⟩
    rw [div_eq_iff hd2]
    field_simp [hd1]
    ring_nf
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div ?_ ?_ denom_mobius_ne_zero
    · exact (continuous_const.mul continuous_subtype_val).sub continuous_const
    · exact continuous_subtype_val.neg.add continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div ?_ ?_ denom_mobiusInv_ne_zero
    · exact (continuous_const.mul continuous_subtype_val).add continuous_const
    · exact continuous_subtype_val.add continuous_const

private noncomputable def ptA : UnitCircle := ⟨1, by simp⟩
private noncomputable def ptB : UnitCircle := ⟨Complex.I, by simp⟩
private noncomputable def ptC : UnitCircle := ⟨-1, by simp⟩

private lemma pt_ne_ab : ptA ≠ ptB := by
  intro h
  have := congr_arg Subtype.val h
  have := congr_arg Complex.re this
  norm_num [ptA, ptB] at this

private lemma pt_ne_ac : ptA ≠ ptC := by
  intro h
  have := congr_arg Subtype.val h
  have := congr_arg Complex.re this
  norm_num [ptA, ptC] at this

private lemma pt_ne_bc : ptB ≠ ptC := by
  intro h
  have := congr_arg Subtype.val h
  have := congr_arg Complex.re this
  norm_num [ptB, ptC] at this

private lemma mobius_ptA : mobiusHomeo ptA = ptC := by
  ext
  change mobiusFun ptA = ptC.1
  simp only [mobiusFun, ptA, ptC]
  have hd := denom_mobius_ne_zero ptA
  simp only [ptA] at hd
  rw [div_eq_iff hd]
  ring

private lemma mobius_ptB : mobiusHomeo ptB = ptA := by
  ext
  change mobiusFun ptB = ptA.1
  simp only [mobiusFun, ptB, ptA]
  have hd := denom_mobius_ne_zero ptB
  simp only [ptB] at hd
  rw [div_eq_iff hd]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma mobius_ptC : mobiusHomeo ptC = ptB := by
  ext
  change mobiusFun ptC = ptB.1
  simp only [mobiusFun, ptC, ptB]
  have hd := denom_mobius_ne_zero ptC
  simp only [ptC] at hd
  rw [div_eq_iff hd]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma part1 :
    ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (γ μ ν : Measure X), IsProbabilityMeasure γ → inOrbit γ μ → inOrbit γ ν →
      wassersteinInfinity μ ν ≤ homeomorphismDistance μ ν := by
  intro X _ _ _ γ μ ν _ _ _
  let : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace (X × X) := ⟨rfl⟩
  refine le_iInf fun h => le_iInf fun hh => ?_
  let f : X → X × X := fun x => (x, h x)
  have hf : Measurable f := (continuous_id.prodMk h.continuous).measurable
  let π : Measure (X × X) := μ.map f
  have hfst : π.map Prod.fst = μ := by
    rw [Measure.map_map continuous_fst.measurable hf]
    exact Measure.map_id
  have hsnd : π.map Prod.snd = ν := by
    rw [Measure.map_map continuous_snd.measurable hf]
    exact hh.2
  refine iInf_le_of_le π (iInf_le_of_le ⟨hfst, hsnd⟩ ?_)
  refine essSup_le_of_ae_le _ ?_
  change ∀ᵐ p ∂π, edist p.1 p.2 ≤ ⨆ x, edist (h x) x
  rw [ae_iff]
  have hm : MeasurableSet {p : X × X | ¬ edist p.1 p.2 ≤ ⨆ x, edist (h x) x} :=
    (isClosed_le (continuous_edist.comp (continuous_fst.prodMk continuous_snd))
      continuous_const).isOpen_compl.measurableSet
  rw [Measure.map_apply hf hm]
  have hpre : f ⁻¹' {p : X × X | ¬ edist p.1 p.2 ≤ ⨆ x, edist (h x) x} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    rw [edist_comm]
    exact le_iSup (fun y => edist (h y) y) x
  rw [hpre, measure_empty]

private lemma edist_ptB_ptA : edist ptB ptA = ENNReal.ofReal (Real.sqrt 2) := by
  rw [edist_dist, Subtype.dist_eq, Complex.dist_eq]
  congr 1
  simp only [ptB, ptA]
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private lemma edist_ptC_ptB : edist ptC ptB = ENNReal.ofReal (Real.sqrt 2) := by
  rw [edist_dist, Subtype.dist_eq, Complex.dist_eq]
  congr 1
  simp only [ptC, ptB]
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private lemma edist_ptC_ptA : edist ptC ptA = (2 : ℝ≥0∞) := by
  rw [edist_dist, Subtype.dist_eq, Complex.dist_eq]
  have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
  simp only [ptC, ptA, h2, ENNReal.ofReal_ofNat]

private lemma part2 :
    ∃ γ μ ν : Measure UnitCircle, IsProbabilityMeasure γ ∧ inOrbit γ μ ∧ inOrbit γ ν ∧
      μ ≪ ν ∧ ν ≪ μ ∧ wassersteinInfinity μ ν < homeomorphismDistance μ ν := by
  let c1 : ℝ≥0∞ := ((1 / 6 : ℝ≥0) : ℝ≥0∞)
  let c2 : ℝ≥0∞ := ((2 / 6 : ℝ≥0) : ℝ≥0∞)
  let c3 : ℝ≥0∞ := ((3 / 6 : ℝ≥0) : ℝ≥0∞)
  have hc1_ne0 : c1 ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
  have hc2_ne0 : c2 ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
  have hc3_ne0 : c3 ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
  have hc11 : c1 + c1 = c2 := by dsimp only [c1, c2]; norm_cast; norm_num
  have hc21 : c2 + c1 = c3 := by dsimp only [c1, c2, c3]; norm_cast; norm_num
  have hsum : c1 + c2 + c3 = 1 := by dsimp only [c1, c2, c3]; norm_cast; norm_num
  have h12 : c2 ≠ c1 := by
    dsimp only [c1, c2]
    intro h
    exact absurd (ENNReal.coe_inj.mp h) (by norm_num)
  have h13 : c3 ≠ c1 := by
    dsimp only [c1, c3]
    intro h
    exact absurd (ENNReal.coe_inj.mp h) (by norm_num)
  let μ : Measure UnitCircle :=
    c1 • Measure.dirac ptA + c2 • Measure.dirac ptB + c3 • Measure.dirac ptC
  let ν : Measure UnitCircle :=
    c2 • Measure.dirac ptA + c3 • Measure.dirac ptB + c1 • Measure.dirac ptC
  refine ⟨μ, μ, ν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hsum
  · refine ⟨Homeomorph.refl UnitCircle, ⟨∅, isCompact_empty, fun x _ => rfl⟩, Measure.map_id⟩
  · refine ⟨mobiusHomeo, ⟨Set.univ, isCompact_univ, fun x hx => (hx (Set.mem_univ x)).elim⟩, ?_⟩
    have hm := mobiusHomeo.continuous.measurable
    ext s hs
    rw [Measure.map_apply hm hs]
    have h1 : ptA ∈ (mobiusHomeo : UnitCircle → UnitCircle) ⁻¹' s ↔ ptC ∈ s := by
      rw [Set.mem_preimage, mobius_ptA]
    have h2 : ptB ∈ (mobiusHomeo : UnitCircle → UnitCircle) ⁻¹' s ↔ ptA ∈ s := by
      rw [Set.mem_preimage, mobius_ptB]
    have h3 : ptC ∈ (mobiusHomeo : UnitCircle → UnitCircle) ⁻¹' s ↔ ptB ∈ s := by
      rw [Set.mem_preimage, mobius_ptC]
    simp only [μ, ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs,
      Set.indicator, Pi.one_apply]
    by_cases ha : ptA ∈ s <;> by_cases hb : ptB ∈ s <;> by_cases hc : ptC ∈ s <;>
      simp [h1, h2, h3, ha, hb, hc] <;> ring
  · intro s hs
    simp only [ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero,
      mul_eq_zero] at hs
    rcases hs with ⟨⟨h1, h2⟩, h3⟩
    have ha : Measure.dirac ptA s = 0 := h1.resolve_left hc2_ne0
    have hb : Measure.dirac ptB s = 0 := h2.resolve_left hc3_ne0
    have hc : Measure.dirac ptC s = 0 := h3.resolve_left hc1_ne0
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, ha, hb, hc, mul_zero,
      add_zero]
  · intro s hs
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero,
      mul_eq_zero] at hs
    rcases hs with ⟨⟨h1, h2⟩, h3⟩
    have ha : Measure.dirac ptA s = 0 := h1.resolve_left hc1_ne0
    have hb : Measure.dirac ptB s = 0 := h2.resolve_left hc2_ne0
    have hc : Measure.dirac ptC s = 0 := h3.resolve_left hc3_ne0
    simp only [ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul, ha, hb, hc, mul_zero,
      add_zero]
  · have hw : wassersteinInfinity μ ν ≤ ENNReal.ofReal (Real.sqrt 2) := by
      let : MeasurableSpace (UnitCircle × UnitCircle) := borel (UnitCircle × UnitCircle)
      have : BorelSpace (UnitCircle × UnitCircle) := ⟨rfl⟩
      let π : Measure (UnitCircle × UnitCircle) :=
        c1 • Measure.dirac (ptA, ptA) +
        c1 • Measure.dirac (ptB, ptA) +
        c1 • Measure.dirac (ptB, ptB) +
        c2 • Measure.dirac (ptC, ptB) +
        c1 • Measure.dirac (ptC, ptC)
      have hfst : π.map Prod.fst = μ := by
        have hf : Measurable (Prod.fst : UnitCircle × UnitCircle → UnitCircle) :=
          continuous_fst.measurable
        ext s hs
        rw [Measure.map_apply hf hs]
        simp only [π, μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs]
        change c1 * s.indicator 1 ptA + c1 * s.indicator 1 ptB + c1 * s.indicator 1 ptB +
              c2 * s.indicator 1 ptC + c1 * s.indicator 1 ptC =
            c1 * s.indicator 1 ptA + c2 * s.indicator 1 ptB + c3 * s.indicator 1 ptC
        calc c1 * s.indicator 1 ptA + c1 * s.indicator 1 ptB + c1 * s.indicator 1 ptB +
              c2 * s.indicator 1 ptC + c1 * s.indicator 1 ptC
            = c1 * s.indicator 1 ptA + (c1 + c1) * s.indicator 1 ptB +
              (c2 + c1) * s.indicator 1 ptC := by ring
          _ = c1 * s.indicator 1 ptA + c2 * s.indicator 1 ptB +
              c3 * s.indicator 1 ptC := by rw [hc11, hc21]
      have hsnd : π.map Prod.snd = ν := by
        have hsn : Measurable (Prod.snd : UnitCircle × UnitCircle → UnitCircle) :=
          continuous_snd.measurable
        ext s hs
        rw [Measure.map_apply hsn hs]
        simp only [π, ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hsn hs), Measure.dirac_apply' _ hs]
        change c1 * s.indicator 1 ptA + c1 * s.indicator 1 ptA + c1 * s.indicator 1 ptB +
              c2 * s.indicator 1 ptB + c1 * s.indicator 1 ptC =
            c2 * s.indicator 1 ptA + c3 * s.indicator 1 ptB + c1 * s.indicator 1 ptC
        calc c1 * s.indicator 1 ptA + c1 * s.indicator 1 ptA + c1 * s.indicator 1 ptB +
              c2 * s.indicator 1 ptB + c1 * s.indicator 1 ptC
            = (c1 + c1) * s.indicator 1 ptA + (c1 + c2) * s.indicator 1 ptB +
              c1 * s.indicator 1 ptC := by ring
          _ = c2 * s.indicator 1 ptA + c3 * s.indicator 1 ptB +
              c1 * s.indicator 1 ptC := by rw [hc11, add_comm c1 c2, hc21]
      refine iInf_le_of_le π (iInf_le_of_le ⟨hfst, hsnd⟩ ?_)
      refine essSup_le_of_ae_le _ ?_
      rw [Filter.EventuallyLE, ae_iff]
      have hm : MeasurableSet
          {p : UnitCircle × UnitCircle | ¬ edist p.1 p.2 ≤ ENNReal.ofReal (Real.sqrt 2)} :=
        (isClosed_le (continuous_edist.comp (continuous_fst.prodMk continuous_snd))
          continuous_const).isOpen_compl.measurableSet
      rw [Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply,
        Measure.smul_apply, Measure.smul_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
        Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
      simp only [Set.indicator, Pi.one_apply, Set.mem_ofPred_eq,
        edist_self, zero_le, edist_ptB_ptA, edist_ptC_ptB, le_refl,
        not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
    have hh : (2 : ℝ≥0∞) ≤ homeomorphismDistance μ ν := by
      refine le_iInf fun k => le_iInf fun hk => ?_
      have hkc : μ.map k {ptC} = ν {ptC} := congr_arg (fun m : Measure UnitCircle => m {ptC}) hk.2
      have hkc' : (μ.map k) {ptC} = μ {k.symm ptC} := by
        rw [Measure.map_apply k.continuous.measurable (measurableSet_singleton ptC)]
        congr 1
        ext x
        simp [k.eq_symm_apply]
      have hnu : ν {ptC} = c1 := by
        simp [ν, Measure.dirac_apply' _ (measurableSet_singleton _),
          pt_ne_ac, pt_ne_ac.symm, pt_ne_bc, pt_ne_bc.symm]
      have hmu_eq : μ {k.symm ptC} = c1 := by rw [← hkc', hkc, hnu]
      have hka : k.symm ptC = ptA := by
        by_contra hne
        have h1 : μ {k.symm ptC} ≠ c1 := by
          simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff]
          by_cases hb : k.symm ptC = ptB
          · simp [hb, pt_ne_ab, pt_ne_ab.symm, pt_ne_bc, pt_ne_bc.symm, h12]
          · by_cases hc : k.symm ptC = ptC
            · simp [hc, pt_ne_ac, pt_ne_ac.symm, pt_ne_bc, pt_ne_bc.symm, h13]
            · simp [hne, hb, hc, Ne.symm hne, Ne.symm hb, Ne.symm hc, hc1_ne0.symm]
        exact h1 hmu_eq
      have hka' : k ptA = ptC := by
        rw [← hka, k.apply_symm_apply]
      calc (2 : ℝ≥0∞) = edist ptC ptA := edist_ptC_ptA.symm
        _ = edist (k ptA) ptA := by rw [hka']
        _ ≤ ⨆ x, edist (k x) x := le_iSup (fun x => edist (k x) x) ptA
    refine lt_of_le_of_lt hw (lt_of_lt_of_le ?_ hh)
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ENNReal.ofReal_lt_ofReal_iff (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num

end OMA.P_mo_495234

theorem OMA.solution : type_of% @OMA.S_mo_495234.main :=
  ⟨OMA.P_mo_495234.part1, OMA.P_mo_495234.part2⟩
