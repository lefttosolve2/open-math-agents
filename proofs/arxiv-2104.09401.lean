import OMAStatements.S_arxiv_2104_09401

namespace OMA.P_arxiv_2104_09401

open OMA.S_arxiv_2104_09401
open MeasureTheory Set

theorem solution : ∀ {κ : ℕ} (F G : Fin κ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (G i)]
    (a b : Fin κ → ℝ),
    (fun i => ∫ x in Ioc (a i) (b i),
      (G i).real (Iic (b i)) - (G i).real (Iic x) ∂(F i)) =
    fun i => ((F i).prod (G i)).real
      {z : ℝ × ℝ | a i < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b i} := by
  intro κ F G _ _ a b
  funext i
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | a i < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b i}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  let g : ℝ → ℝ := fun x => (G i).real (Iic (b i)) - (G i).real (Iic x)
  have hslice_in : ∀ x ∈ Ioc (a i) (b i), Prod.mk x ⁻¹' S = Ioc x (b i) := by
    intro x hx
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_Ioc, S]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hx.1, h.1, h.2⟩⟩
  have hslice_out : ∀ x, x ∉ Ioc (a i) (b i) → Prod.mk x ⁻¹' S = ∅ := by
    intro x hx
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, S]
    rintro ⟨h1, h2, h3⟩
    exact hx ⟨h1, h2.le.trans h3⟩
  have hG_Ioc : ∀ x ∈ Ioc (a i) (b i), G i (Ioc x (b i)) = ENNReal.ofReal (g x) := by
    intro x hx
    have hdiff : Iic (b i) \ Iic x = Ioc x (b i) := by
      ext y
      simp [not_le]
    have hsub : Iic x ⊆ Iic (b i) := Iic_subset_Iic.mpr hx.2
    have hm : G i (Ioc x (b i)) = G i (Iic (b i)) - G i (Iic x) := by
      rw [← hdiff, measure_diff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _)]
    have htoReal : (G i (Ioc x (b i))).toReal = g x := by
      rw [hm, ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
      rfl
    rw [← htoReal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hg_nonneg : ∀ x ∈ Ioc (a i) (b i), 0 ≤ g x := by
    intro x hx
    show 0 ≤ (G i).real (Iic (b i)) - (G i).real (Iic x)
    have hle : (G i).real (Iic x) ≤ (G i).real (Iic (b i)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hx.2))
    linarith
  have hg_meas : Measurable g := by
    have hmono : Monotone (fun x : ℝ => (G i).real (Iic x)) := fun x y hxy =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hxy))
    exact measurable_const.sub hmono.measurable
  have hg_int : IntegrableOn g (Ioc (a i) (b i)) (F i) := by
    refine Integrable.mono' (integrable_const ((G i).real (Iic (b i))))
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (hg_nonneg x hx)]
    show (G i).real (Iic (b i)) - (G i).real (Iic x) ≤ (G i).real (Iic (b i))
    have : 0 ≤ (G i).real (Iic x) := ENNReal.toReal_nonneg
    linarith
  have hprod : ((F i).prod (G i)) S = ENNReal.ofReal (∫ x in Ioc (a i) (b i), g x ∂(F i)) := by
    rw [Measure.prod_apply hS]
    have hfun : (fun x => G i (Prod.mk x ⁻¹' S)) =
        (Ioc (a i) (b i)).indicator (fun x => ENNReal.ofReal (g x)) := by
      funext x
      by_cases hx : x ∈ Ioc (a i) (b i)
      · rw [indicator_of_mem hx, hslice_in x hx, hG_Ioc x hx]
      · rw [indicator_of_notMem hx, hslice_out x hx, measure_empty]
    rw [hfun, lintegral_indicator measurableSet_Ioc]
    symm
    exact ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioc hg_nonneg)
  have hint_nonneg : 0 ≤ ∫ x in Ioc (a i) (b i), g x ∂(F i) :=
    setIntegral_nonneg measurableSet_Ioc hg_nonneg
  change ∫ x in Ioc (a i) (b i), g x ∂(F i) = (((F i).prod (G i)) S).toReal
  rw [hprod, ENNReal.toReal_ofReal hint_nonneg]

end OMA.P_arxiv_2104_09401

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main := OMA.P_arxiv_2104_09401.solution
