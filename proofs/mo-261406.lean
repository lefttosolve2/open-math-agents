import OMAStatements.S_mo_261406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  have r0 : ∀ k : ℤ, OMA.S_mo_261406.root k 0 = 1 := fun _ => rfl
  have r1 : ∀ k : ℤ, OMA.S_mo_261406.root k 1 = 1 := fun _ => rfl
  have r2 : ∀ k : ℤ, OMA.S_mo_261406.root k 2 = k := fun _ => rfl
  have r3 : ∀ k : ℤ, OMA.S_mo_261406.root k 3 = 0 := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    have h2 := congrFun h 2
    rw [r2, r2] at h2
    exact h2
  · intro k
    simp only [OMA.S_mo_261406.pair, r0, r1, r2, r3]
    ring
  · intro k x y
    simp only [OMA.S_mo_261406.pair, OMA.S_mo_261406.reflect, r0, r1, r2, r3]
    ring
  · intro k x
    funext i
    simp only [OMA.S_mo_261406.pair, OMA.S_mo_261406.reflect, r0, r1, r2, r3]
    ring
