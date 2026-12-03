import OMAStatements.S_mo_210195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y; constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x = 0 := by simpa using h2
    have hy : y = 0 := by simpa using h3
    subst hx hy; simp at h1; exact ⟨rfl, rfl, h1⟩
  · rintro ⟨rfl, rfl, rfl⟩; norm_num
