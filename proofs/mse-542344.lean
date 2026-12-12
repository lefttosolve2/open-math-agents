import OMAStatements.S_mse_542344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_542344.main := by
  refine ⟨⟨{0}ᶜ, isOpen_compl_singleton, dense_compl_singleton 0, fun h => ?_⟩, fun A hA hd z => ?_⟩
  · have h0 : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ) := by
      rw [h]
      exact Set.mem_univ _
    exact h0 (Set.mem_singleton 0)
  · have h2 : Dense ((Homeomorph.subLeft z) ⁻¹' A) := hd.preimage (Homeomorph.subLeft z).isOpenMap
    obtain ⟨x, hx1, hx2⟩ := (hd.inter_of_isOpen_left h2 hA).nonempty
    exact ⟨x, hx1, z - x, hx2, by ring⟩
