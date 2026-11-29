import OMAStatements.S_arxiv_2611_25532
import Mathlib

open OMA.S_arxiv_2611_25532 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25532.main := by
  intro G _ a b h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact h rfl
  · intro e; apply h; have : b = 1 := by simpa using e
    subst this; simp
  · intro e; apply h; have : a = 1 := by simpa using e
    subst this; simp
  · intro e; apply h; have : b = 1 := by simpa using e
    subst this; simp
  · intro e; apply h; have : a = 1 := by simpa using e
    subst this; simp
  · intro T h1 h2; rw [h1, h2]; exact h
