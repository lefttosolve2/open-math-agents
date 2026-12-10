import OMAStatements.S_mo_322598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (fun z => z ≤ x), ?_⟩
  intro x y
  constructor
  · intro h
    have hx : x ∈ Finset.univ.filter (fun z => z ≤ x) := by simp
    have := h hx
    simpa using this
  · intro hxy z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact le_trans hz hxy
