import OMAStatements.S_mse_3888131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3888131.main := by
  intro A R hs hf x
  obtain ⟨z, ⟨y, hxy, _⟩, _⟩ := hf x
  refine ⟨y, hxy, fun w hxw => ?_⟩
  obtain ⟨v, _, hv⟩ := hf w
  have h1 := hv y ⟨x, hs _ _ hxw, hxy⟩
  have h2 := hv w ⟨x, hs _ _ hxw, hxw⟩
  exact h2.trans h1.symm
