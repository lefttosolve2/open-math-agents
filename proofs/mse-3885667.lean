import OMAStatements.S_mse_3885667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3885667.main := by
  intro A B f hf
  refine ⟨Set.range (Function.surjInv hf), fun c => f c, ?_, ?_⟩
  · rintro ⟨_, b1, rfl⟩ ⟨_, b2, rfl⟩ h
    simp only [Function.surjInv_eq] at h
    subst h
    rfl
  · intro b
    exact ⟨⟨Function.surjInv hf b, b, rfl⟩, Function.surjInv_eq hf b⟩
