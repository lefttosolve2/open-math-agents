import OMAStatements.S_mo_426829
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  constructor
  · intro S T
    constructor
    · intro h x hx
      exact h ⟨x, hx, rfl⟩
    · intro h y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact h hx
  · intro T S
    constructor
    · intro h b hb a ha
      apply h
      change f a ∈ T
      rw [ha]
      exact hb
    · intro h a ha
      change f a ∈ T at ha
      exact h ha a rfl
