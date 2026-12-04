import OMAStatements.S_mo_144206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by

  have key : ∀ x : OMA.S_mo_144206.A, OMA.S_mo_144206.eps * x = TrivSqZeroExt.inr x.fst := by
    intro x
    apply TrivSqZeroExt.ext <;> simp [OMA.S_mo_144206.eps]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp [OMA.S_mo_144206.eps] at this
  · rw [key]; simp [OMA.S_mo_144206.eps]
  · intro x
    rw [key]
    constructor
    · intro h
      have h1 : x.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd h
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      rw [key]
      apply TrivSqZeroExt.ext <;> simp [h1]
    · rintro ⟨y, rfl⟩
      rw [key]; simp
  · intro x hx
    rw [key, hx]
    intro h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
