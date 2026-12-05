import OMAStatements.S_mo_334058
open OMA.S_mo_334058
open MeasureTheory
namespace OMAAux_S_mo_334058
open MeasureTheory
theorem main_aux : (∀ x : ℝ, deriv (fun y : ℝ => deriv (fun _ : ℝ => (1:ℝ)) y) x = 0) ∧
  MemLp (fun _ : ℝ => (0:ℝ)) 2 volume ∧ ¬ MemLp (fun _ : ℝ => (1:ℝ)) 2 volume  := by
  refine ⟨?_, MemLp.zero, ?_⟩
  · intro x
    simp
  · rw [memLp_const_iff (by norm_num) (by norm_num)]
    simp
end OMAAux_S_mo_334058

theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by exact @OMAAux_S_mo_334058.main_aux
