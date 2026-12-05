import OMAStatements.S_arxiv_2104_09401
import Mathlib

/-!
The product measure of the set S = {a < z.1 < z.2 ≤ b} is the integral over x of the measure of
the slice of S at x. That slice is Iic b minus Iic x when x lies in Ioc a b and is empty
otherwise, so the integrand is the indicator of Ioc a b times G(Iic b) - G(Iic x).
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main := by
  have key : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a b : ℝ),
      ∫ x in Ioc a b, ν.real (Iic b) - ν.real (Iic x) ∂μ =
        (μ.prod ν).real {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} := by
    intro μ ν _ _ a b
    have hS : MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
    have hslice : ∀ x : ℝ,
        ν.real (Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b}) =
          (Ioc a b).indicator (fun x => ν.real (Iic b) - ν.real (Iic x)) x := by
      intro x
      by_cases hx : x ∈ Ioc a b
      · rw [indicator_of_mem hx]
        have he : Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} =
            Iic b \ Iic x := by
          ext y
          show (a < x ∧ x < y ∧ y ≤ b) ↔ (y ≤ b ∧ ¬ y ≤ x)
          constructor
          · rintro ⟨-, h2, h3⟩
            exact ⟨h3, not_le.2 h2⟩
          · rintro ⟨h3, h2⟩
            exact ⟨hx.1, not_le.1 h2, h3⟩
        rw [he, measureReal_sdiff (Iic_subset_Iic.2 hx.2) measurableSet_Iic]
      · rw [indicator_of_notMem hx]
        have he : Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun y hy => hx ?_
          obtain ⟨h1, h2, h3⟩ := (hy : a < x ∧ x < y ∧ y ≤ b)
          exact ⟨h1, h2.le.trans h3⟩
        rw [he, measureReal_empty]
    rw [measureReal_def (μ.prod ν), Measure.prod_apply hS, ← integral_toReal
      (measurable_measure_prodMk_left hS).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _), ← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hslice x).symm)
  intro κ F G _ _ a b
  funext i
  exact key (F i) (G i) (a i) (b i)
