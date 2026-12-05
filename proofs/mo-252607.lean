import OMAStatements.S_mo_252607
open OMA.S_mo_252607
open MeasureTheory
namespace OMAAux_S_mo_252607
open MeasureTheory
theorem main_aux : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ) (X : Fin d → Ω → ℝ) (t B : ℝ),
    (∀ i, μ.real {ω | t ≤ |X i ω|} ≤ B) →
    μ.real {ω | ∃ i, t ≤ |X i ω|} ≤ (d:ℝ)*B  := by
  intro Ω _ μ _ d X t B h
  have e : {ω | ∃ i, t ≤ |X i ω|} = ⋃ i, {ω | t ≤ |X i ω|} := by
    ext ω; simp
  rw [e]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => h i
    _ = (d:ℝ)*B := by simp
end OMAAux_S_mo_252607

theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by exact @OMAAux_S_mo_252607.main_aux
