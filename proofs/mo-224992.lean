import OMAStatements.S_mo_224992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224992.main := by
  refine ⟨ℕ, fun x y => x + y + 1, 0, 0,
    fun x y => y = x ∨ ∃ z w, x = y + z + 1 ∨ x = z + y + 1 ∨ x = (z + y + 1) + w + 1,
    ?_, ?_, ?_, ?_, fun _ _ => Iff.rfl⟩
  · intro x y z
    dsimp only
    omega
  · intro x y z w h
    dsimp only at h ⊢
    rcases lt_trichotomy x z with hxz | hxz | hxz
    · exact Or.inr ⟨z - x - 1, Or.inl ⟨by omega, by omega⟩⟩
    · exact Or.inl ⟨hxz, by omega⟩
    · exact Or.inr ⟨x - z - 1, Or.inr ⟨by omega, by omega⟩⟩
  · intro x y
    dsimp only
    omega
  · intro x y
    dsimp only
    omega
