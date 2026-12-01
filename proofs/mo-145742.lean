import OMAStatements.S_mo_145742

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_mo_145742

private def phaseSlab (a : ℝ) : Set Phase :=
  Ioc 0 a ×ˢ (Ioc 0 1 ×ˢ (Ioc 0 1 ×ˢ univ))

private def boxSlab (a : ℝ) : Set (ℝ × Phase) := univ ×ˢ phaseSlab a

private theorem measurableSet_phaseSlab (a : ℝ) : MeasurableSet (phaseSlab a) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod (measurableSet_Ioc.prod MeasurableSet.univ))

private theorem measurableSet_boxSlab (a : ℝ) : MeasurableSet (boxSlab a) :=
  MeasurableSet.univ.prod (measurableSet_phaseSlab a)

private theorem boxSlab_mono : Monotone boxSlab := by
  intro a b hab
  exact Set.prod_mono_right (Set.prod_mono_left (Ioc_subset_Ioc_right hab))

private theorem phaseMeasure_slab (ν : Measure Velocity) [IsFiniteMeasure ν] (a : ℝ) :
    phaseMeasure ν (phaseSlab a) = ENNReal.ofReal a * ν univ := by
  simp [phaseMeasure, phaseSlab, Measure.prod_prod, Real.volume_Ioc]

private theorem boxMeasure_slab (ν : Measure Velocity) [IsFiniteMeasure ν] {a : ℝ}
    (ha : a ≤ 1) : boxMeasure ν (boxSlab a) = ENNReal.ofReal a * ν univ := by
  have hsub : (Ioc 0 a : Set ℝ) ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ha
  simp [boxMeasure, boxSlab, phaseSlab, Measure.prod_prod, Measure.restrict_apply,
    measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc,
    show (2 : ℝ) - 1 = 1 by norm_num]

private noncomputable def spike (ε : ℝ) : Phase → ℝ :=
  (phaseSlab ((1 - ε) ^ 2)).indicator (fun _ => (1 - ε)⁻¹)

private noncomputable def spikeValue (ε : ℝ) : ℝ :=
  2 * (1 - ε)⁻¹ + ε * ((1 - ε)⁻¹) ^ 2

private theorem transformed_spike (ε : ℝ) :
    transformed (fun e _ => spike e) ε =
      (boxSlab ((1 - ε) ^ 2)).indicator (fun _ => spikeValue ε) := by
  funext p
  by_cases hp : p.2 ∈ phaseSlab ((1 - ε) ^ 2)
  · have hb : p ∈ boxSlab ((1 - ε) ^ 2) := ⟨mem_univ _, hp⟩
    simp [transformed, spike, spikeValue, hp, hb]
  · have hb : p ∉ boxSlab ((1 - ε) ^ 2) := fun h => hp h.2
    simp [transformed, spike, hp, hb]

private theorem integral_spike_sq (ν : Measure Velocity) [IsFiniteMeasure ν] (ε : ℝ) :
    (∫ x, spike ε x ^ 2 ∂phaseMeasure ν) ≤ (ν univ).toReal := by
  have hsq : (fun x => spike ε x ^ 2) =
      (phaseSlab ((1 - ε) ^ 2)).indicator (fun _ => ((1 - ε)⁻¹) ^ 2) := by
    funext x
    by_cases hx : x ∈ phaseSlab ((1 - ε) ^ 2) <;> simp [spike, hx]
  rw [hsq, integral_indicator_const _ (measurableSet_phaseSlab _), smul_eq_mul,
    measureReal_def, phaseMeasure_slab, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  by_cases h : 1 - ε = 0
  · simp [h]
  · apply le_of_eq
    field_simp

private theorem integral_transformed_spike (ν : Measure Velocity) [IsFiniteMeasure ν]
    {ε b : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hb : (1 - ε) ^ 2 ≤ b) :
    (∫ p in boxSlab b, transformed (fun e _ => spike e) ε p ∂boxMeasure ν) =
      (ν univ).toReal * (2 - ε) := by
  have hpos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hle : (1 - ε) ^ 2 ≤ (1 : ℝ) := by
    simpa using pow_le_pow_left₀ hpos.le (show 1 - ε ≤ 1 by linarith [hε.1]) 2
  rw [transformed_spike, ← integral_indicator (measurableSet_boxSlab b),
    indicator_indicator, inter_eq_right.mpr (boxSlab_mono hb),
    integral_indicator_const _ (measurableSet_boxSlab _), smul_eq_mul,
    measureReal_def, boxMeasure_slab ν hle, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), spikeValue]
  field_simp [hpos.ne']
  ring

private theorem weak_setIntegral_continuous {μ : Measure (ℝ × Phase)} (s : Set (ℝ × Phase)) :
    Continuous (fun f : WeakSpace ℝ (Lp ℝ 1 μ) => ∫ p in s, weakToL1 f p ∂μ) := by
  let L : Lp ℝ 1 μ →L[ℝ] ℝ := (L1.integralCLM (μ := μ.restrict s)).comp
    (LpToLpRestrictCLM (ℝ × Phase) ℝ ℝ μ 1 s)
  have h : Continuous (fun f : WeakSpace ℝ (Lp ℝ 1 μ) => L (weakToL1 f)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ (Lp ℝ 1 μ)).flip L
  convert h using 1
  funext f
  change (∫ p in s, weakToL1 f p ∂μ) =
    L1.integralCLM (LpToLpRestrictCLM (ℝ × Phase) ℝ ℝ μ 1 s (weakToL1 f))
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact (integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s (weakToL1 f))).symm

-- The finite intersection argument is adapted from `hPoint` in proofs/mo-468285.lean.
private theorem noncompact_of_concentration {μ : Measure (ℝ × Phase)}
    {K : Set (WeakSpace ℝ (Lp ℝ 1 μ))} {s : ℕ → Set (ℝ × Phase)}
    (hs : ∀ n, MeasurableSet (s n)) (hanti : Antitone s) (hempty : ⋂ n, s n = ∅)
    {m : ℝ} (hm : 0 < m)
    (h : ∀ n : ℕ, ∃ f ∈ K, ∀ k ≤ n, m ≤ ∫ p in s k, weakToL1 f p ∂μ) :
    ¬ IsCompact K := by
  intro hK
  let D (k : ℕ) : Set (WeakSpace ℝ (Lp ℝ 1 μ)) := {f | m ≤ ∫ p in s k, weakToL1 f p ∂μ}
  have hD (k : ℕ) : IsClosed (D k) :=
    isClosed_le continuous_const (weak_setIntegral_continuous (s k))
  have hfip (u : Finset ℕ) : (K ∩ ⋂ k ∈ u, D k).Nonempty := by
    obtain ⟨f, hf, hfu⟩ := h (u.sup id)
    refine ⟨f, hf, mem_iInter.mpr fun k => mem_iInter.mpr fun hk => ?_⟩
    exact hfu k (Finset.le_sup (f := id) hk)
  obtain ⟨f, _, hf⟩ := hK.inter_iInter_nonempty D hD hfip
  have ht := tendsto_setIntegral_of_antitone (f := (weakToL1 f : ℝ × Phase → ℝ)) hs hanti
    ⟨0, (L1.integrable_coeFn (weakToL1 f)).integrableOn⟩
  rw [hempty, setIntegral_empty] at ht
  exact hm.not_ge (ge_of_tendsto' ht (fun n => mem_iInter.mp hf n))

private noncomputable def scale (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private theorem scale_lt_one (n : ℕ) : scale n < 1 := by
  exact (inv_lt_one₀ (by positivity : 0 < (n : ℝ) + 2)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem scale_antitone : Antitone scale := by
  intro n k h
  exact inv_anti₀ (by positivity : 0 < (n : ℝ) + 2) (add_le_add_left (Nat.cast_le.mpr h) 2)

private theorem scale_tendsto_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
    tendsto_natCast_atTop_atTop)

private theorem iInter_boxSlab_scale : (⋂ n, boxSlab (scale n ^ 2)) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have hfirst (n : ℕ) : p.2.1 ∈ Ioc 0 (scale n ^ 2) := (mem_iInter.mp hp n).2.1
  have ht : Tendsto (fun n => scale n ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using scale_tendsto_zero.pow 2
  exact (hfirst 0).1.not_ge (ge_of_tendsto' ht fun n => (hfirst n).2)

end OMA.S_mo_145742

open OMA.S_mo_145742 in
theorem OMA.solution : type_of% @OMA.S_mo_145742.main := by
  intro ν hν hpos
  let : IsFiniteMeasure ν := hν
  let : IsFiniteMeasure (boxMeasure ν) := by unfold boxMeasure; infer_instance
  let φ : ℝ → ℝ → Phase → ℝ := fun ε _ => spike ε
  let C := (ν univ).toReal + 1
  refine ⟨φ, C, by dsimp [C]; positivity, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro ε _ t
    exact (locallyIntegrable_const _).indicator (measurableSet_phaseSlab _)
  · intro ε _ t _
    refine ⟨memLp_indicator_const 2 (measurableSet_phaseSlab _) _ (Or.inr ?_), ?_⟩
    · rw [phaseMeasure_slab]
      exact ENNReal.mul_ne_top (by simp) (measure_ne_top ν univ)
    · exact (integral_spike_sq ν ε).trans_lt (by dsimp [C]; linarith)
  · have hmem (ε : ℝ) : MemLp (transformed φ ε) 1 (boxMeasure ν) := by
      rw [show transformed φ ε = _ from transformed_spike ε]
      exact memLp_indicator_const 1 (measurableSet_boxSlab _) _
        (Or.inr (measure_ne_top _ _))
    let F (ε : ℝ) := toWeakSpace ℝ (Lp ℝ 1 (boxMeasure ν))
      ((hmem ε).toLp (transformed φ ε))
    have hF (ε : ℝ) : (weakToL1 (F ε) : ℝ × Phase → ℝ) =ᵐ[boxMeasure ν] transformed φ ε :=
      (hmem ε).coeFn_toLp
    refine ⟨F, fun ε _ => hF ε, ?_⟩
    have hm : 0 < (ν univ).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    refine noncompact_of_concentration (s := fun n => boxSlab (scale n ^ 2))
      (fun n => measurableSet_boxSlab _) ?_ iInter_boxSlab_scale hm ?_
    · intro n k hnk
      exact boxSlab_mono (pow_le_pow_left₀ (scale_pos k).le (scale_antitone hnk) 2)
    · intro n
      let ε := 1 - scale n
      have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (scale_lt_one n), sub_lt_self _ (scale_pos n)⟩
      refine ⟨F ε, subset_closure ⟨ε, ⟨hε.1, hε.2.le⟩, rfl⟩, ?_⟩
      intro k hk
      have hsub : (1 - ε) ^ 2 ≤ scale k ^ 2 := by
        rw [show 1 - ε = scale n by dsimp [ε]; ring]
        exact pow_le_pow_left₀ (scale_pos n).le (scale_antitone hk) 2
      rw [setIntegral_congr_ae (measurableSet_boxSlab _) ((hF ε).mono fun _ hp _ => hp),
        show (∫ p in boxSlab (scale k ^ 2), transformed φ ε p ∂boxMeasure ν) = _ from
          integral_transformed_spike ν hε hsub]
      exact le_mul_of_one_le_right hm.le (by linarith [hε.2])
