import OMAStatements.S_mo_132854
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hω hη _ _
  have hω' : ∀ e, 0 ≤ ω e (J e) := by
    intro e
    by_cases he : e = 0
    · subst he; simp
    · exact (hω e he).le
  have hη' : ∀ f, 0 ≤ η f (K f) := by
    intro f
    by_cases hf : f = 0
    · subst hf; simp
    · exact (hη f hf).le
  refine ⟨fun e f h => ?_, fun e₁ e₂ f₁ f₂ => ?_⟩
  · rcases h with h | h
    · linarith [hω e h, hη' f]
    · linarith [hη f h, hω' e]
  · rename_i hJ hK
    rw [hJ, hK]
