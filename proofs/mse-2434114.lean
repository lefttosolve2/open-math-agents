import OMAStatements.S_mse_2434114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2434114.main := by
  intro A R
  constructor
  · rintro ⟨hs, ht⟩ x y
    constructor
    · intro h
      exact ⟨y, h, ht _ _ _ (hs _ _ h) h⟩
    · rintro ⟨z, hxz, hyz⟩
      exact ht _ _ _ hxz (hs _ _ hyz)
  · intro h
    have hs : ∀ x y, R x y → R y x := by
      intro x y hxy
      obtain ⟨z, h1, h2⟩ := (h x y).1 hxy
      exact (h y x).2 ⟨z, h2, h1⟩
    exact ⟨hs, fun x y w hxy hyw => (h x w).2 ⟨y, hxy, hs _ _ hyw⟩⟩
