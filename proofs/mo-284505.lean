import OMAStatements.S_mo_284505
open OMA.S_mo_284505
open MeasureTheory Set
namespace OMAAux_S_mo_284505
open MeasureTheory Set
theorem main_aux :
    Measure.dirac (0 : ℝ) (Icc 0 1) = 1 ∧
    Measure.dirac (0 : ℝ) (Ioo 0 1) = 0 ∧
    (∫ x, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∂(Measure.dirac 0)) = 1 ∧
    (∫ x, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∂(Measure.dirac 0)) = 0  := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [integral_dirac]; simp
  · rw [integral_dirac]; simp
end OMAAux_S_mo_284505

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by exact @OMAAux_S_mo_284505.main_aux
