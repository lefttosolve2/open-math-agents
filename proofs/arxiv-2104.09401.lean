import OMAStatements.S_arxiv_2104_09401

open Set MeasureTheory Filter
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main := by
  intro κ F G _ _ a b
  funext i
  let S := {z : ℝ × ℝ | a i < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b i}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  let f (x : ℝ) := (G i) (Prod.mk x ⁻¹' S)
  have hf : Measurable f := measurable_measure_prodMk_left hS
  have hsec (x : ℝ) : Prod.mk x ⁻¹' S =
      if x ∈ Ioc (a i) (b i) then Ioc x (b i) else ∅ := by
    ext y
    by_cases h : x ∈ Ioc (a i) (b i)
    · simp [S, h, h.1]
    · simp only [h, if_false, mem_empty_iff_false, iff_false, S, mem_preimage, mem_setOf_eq]
      rintro ⟨ha,hxy,hy⟩
      exact h ⟨ha,hxy.le.trans hy⟩
  change _ = ((F i).prod (G i) S).toReal
  rw [Measure.prod_apply hS, ← integral_toReal hf.aemeasurable (Eventually.of_forall fun x => measure_lt_top _ _),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (Ioc (a i) (b i)).indicator
    (fun x => (G i).real (Iic (b i)) - (G i).real (Iic x)) x = (f x).toReal
  by_cases hx : x ∈ Ioc (a i) (b i)
  · rw [indicator_of_mem hx]
    change ((G i) (Iic (b i))).toReal - ((G i) (Iic x)).toReal = _
    have hs : Iic x ⊆ Iic (b i) := Iic_subset_Iic.mpr hx.2
    have he : Ioc x (b i) = Iic (b i) \ Iic x := by
      ext y
      simp [not_le, and_comm]
    simp only [f, hsec, if_pos hx, he,
      measure_sdiff hs measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hs) (measure_ne_top _ _)]
  · rw [indicator_of_notMem hx]
    simp only [f, hsec, if_neg hx, measure_empty, ENNReal.toReal_zero]
