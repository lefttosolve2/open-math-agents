import OMAStatements.S_mo_322598
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (fun z => z ≤ x), fun x y => ?_⟩
  constructor
  · intro h
    have : x ∈ Finset.univ.filter (fun z => z ≤ y) := h (by simp)
    simpa using this
  · intro hxy z hz
    simp at hz ⊢
    exact hz.trans hxy
