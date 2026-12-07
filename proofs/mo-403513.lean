import OMAStatements.S_mo_403513
import Mathlib

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval

theorem mo403513_part1 {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] [Nonempty X]
    [StandardBorelSpace X] (κ : Kernel Y X) :
    IsMarkovKernel κ ↔ ∃ f : Y → I → X, Measurable f ∧ Measurable (uncurry f) ∧
      ∀ y, Measure.map (f y) volume = κ y := by
  constructor
  · intro hκ
    obtain ⟨f, hf, hmap⟩ := κ.exists_measurable_map_eq_unitInterval
    refine ⟨f, ?_, hf, hmap⟩
    rw [measurable_pi_iff]
    intro i
    exact hf.comp (measurable_id.prodMk measurable_const)
  · rintro ⟨f, -, hf, hmap⟩
    refine ⟨fun y => ?_⟩
    rw [← hmap y]
    exact Measure.isProbabilityMeasure_map (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable

theorem OMA.solution : type_of% @OMA.S_mo_403513.main := by
  refine ⟨fun {Y X} _ _ _ _ κ => mo403513_part1 κ, ?_⟩
  let μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)
  let f : Bool → Bool → ℝ := fun _ x => if x then 1 else 0
  let g : Bool → Bool → ℝ := fun y x => if y then (if x then 0 else 1) else (if x then 1 else 0)
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  refine ⟨μ, f, g, hμ, Measurable.of_discrete, Measurable.of_discrete, ?_, ?_⟩
  · intro y
    cases y
    · rfl
    · simp only [μ, f, g, Measure.map_smul, Measure.map_add _ _ (Measurable.of_discrete),
        Measure.map_dirac' Measurable.of_discrete]
      simp
      rw [add_comm]
  · intro h
    have := congrArg (fun m : Measure (ℝ × ℝ) => m {((1 : ℝ), (1 : ℝ))}) h
    simp only [μ, f, g, Measure.map_smul, Measure.map_add _ _ (Measurable.of_discrete),
      Measure.map_dirac' Measurable.of_discrete] at this
    simp at this
