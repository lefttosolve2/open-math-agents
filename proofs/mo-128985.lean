import OMAStatements.S_mo_128985
open OMA.S_mo_128985
namespace OMAAux_S_mo_128985

theorem main_aux : ∀ (X : Type*) [PseudoMetricSpace X] (c : ℝ), 0 < c →
    (∀ x y : X, 0 < dist x y + c) ∧
    (∀ x y : X, dist x y + c = dist y x + c) ∧
    (∀ x y z : X, dist x z + c ≤ (dist x y + c) + (dist y z + c)) ∧
    (∀ x : X, dist x x + c = c)  := by
  intro X _ c hc
  refine ⟨fun x y => by positivity, fun x y => by rw [dist_comm], fun x y z => ?_, fun x => by simp⟩
  linarith [dist_triangle x y z]
end OMAAux_S_mo_128985

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by exact @OMAAux_S_mo_128985.main_aux
