import OMAStatements.S_mo_322598
import Mathlib

open OMA.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (· ≤ x), fun x y => ⟨fun h => ?_, fun h z hz => ?_⟩⟩
  · have hx : x ∈ Finset.univ.filter (· ≤ x) := by simp
    simpa using h hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact le_trans hz h
