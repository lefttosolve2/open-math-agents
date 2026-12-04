import OMAStatements.S_mo_132854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by

  intro E F _ _ _ _ J K ω η h1 h2 h3 h4
  refine ⟨?_, fun e₁ e₂ f₁ f₂ => by rw [h3, h4]⟩
  intro e f hef
  have a : 0 ≤ ω e (J e) := by
    by_cases he : e = 0
    · subst he; simp
    · exact (h1 e he).le
  have b : 0 ≤ η f (K f) := by
    by_cases hf : f = 0
    · subst hf; simp
    · exact (h2 f hf).le
  rcases hef with he | hf
  · linarith [h1 e he]
  · linarith [h2 f hf]
