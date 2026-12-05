import OMAStatements.S_mo_308475
open OMA.S_mo_308475
open scoped ENNReal
open Set MeasureTheory
namespace OMAAux_S_mo_308475
open scoped ENNReal
open Set MeasureTheory
theorem main_aux :
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ ∧
    (∀ c : ℝ≥0∞, c ≠ 0 →
      c * ((volume : Measure ℝ).prod (volume : Measure ℝ))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ≠ 1)  := by
  have h : ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = ⊤ := by
    rw [Measure.prod_prod]
    simp
  refine ⟨h, fun c hc => ?_⟩
  rw [h, ENNReal.mul_top hc]
  exact ENNReal.top_ne_one
end OMAAux_S_mo_308475

theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by exact @OMAAux_S_mo_308475.main_aux
