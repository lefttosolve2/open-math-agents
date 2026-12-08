import OMAStatements.S_mse_209824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_209824.main := by
  refine ⟨fun X _ U hU => hU.subset_interior_iff.mpr subset_closure, fun h => ?_⟩
  have h1 := h {0}ᶜ isOpen_compl_singleton
  rw [closure_compl_singleton, interior_univ] at h1
  have h0 : (0 : ℝ) ∈ (Set.univ : Set ℝ) := Set.mem_univ _
  rw [h1] at h0
  exact h0 (Set.mem_singleton 0)
