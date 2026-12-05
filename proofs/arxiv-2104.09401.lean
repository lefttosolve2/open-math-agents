import OMAStatements.S_arxiv_2104_09401
import Mathlib

open MeasureTheory Set in
lemma OMA.helper_2104_09401 (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b : ℝ) :
    ∫ x in Ioc a b, (ν.real (Iic b) - ν.real (Iic x)) ∂μ =
      (μ.prod ν).real {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} := by
  have hS : MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} := by
    have h1 : MeasurableSet {z : ℝ × ℝ | a < z.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have h3 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ b} :=
      measurableSet_le measurable_snd measurable_const
    exact h1.inter (h2.inter h3)
  rw [measureReal_def (μ.prod ν), Measure.prod_apply hS,
    ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (Filter.Eventually.of_forall fun x => measure_lt_top ν _),
    ← integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  by_cases hax : a < x
  · by_cases hxb : x ≤ b
    · have hsec : Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} = Iic b \ Iic x := by
        ext y
        simp only [mem_preimage, mem_setOf_eq, mem_diff, mem_Iic, not_le]
        constructor
        · rintro ⟨-, h1, h2⟩
          exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩
          exact ⟨hax, h1, h2⟩
      rw [indicator_of_mem (show x ∈ Ioc a b from ⟨hax, hxb⟩), hsec, ← measureReal_def ν (Iic b \ Iic x),
        measureReal_sdiff (Iic_subset_Iic.2 hxb) measurableSet_Iic]
    · have hsec : Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} = ∅ := by
        ext y
        simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, h1, h2⟩
        exact hxb (h1.le.trans h2)
      rw [indicator_of_notMem (fun h : x ∈ Ioc a b => hxb h.2), hsec]
      simp
  · have hsec : Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} = ∅ := by
      ext y
      simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h, -⟩
      exact hax h
    rw [indicator_of_notMem (fun h : x ∈ Ioc a b => hax h.1), hsec]
    simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main := by
  intro κ F G _ _ a b
  funext i
  exact OMA.helper_2104_09401 (F i) (G i) (a i) (b i)
