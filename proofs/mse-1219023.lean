import OMAStatements.S_mse_1219023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1219023.main := by
  refine ⟨fun α P Q => exists_or, fun h => ?_⟩
  have h2 := (h Bool (fun x => x = true) (fun x => x = false)).2 ⟨⟨true, rfl⟩, ⟨false, rfl⟩⟩
  obtain ⟨x, hx1, hx2⟩ := h2
  exact absurd (hx1.symm.trans hx2) (by decide)
