import OMAStatements.S_mo_144206
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have key : ∀ x : OMA.S_mo_144206.A, OMA.S_mo_144206.eps * x = TrivSqZeroExt.inr x.fst := by
    intro x
    ext <;> simp [OMA.S_mo_144206.eps]
  refine ⟨?_, ?_, fun x => ?_, fun x hx => ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp [OMA.S_mo_144206.eps] at this
  · rw [key]
    ext <;> simp [OMA.S_mo_144206.eps]
  · rw [key]
    constructor
    · intro h
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      rw [key]
      have h1 := congrArg TrivSqZeroExt.snd h
      simp at h1
      ext <;> simp [h1]
    · rintro ⟨y, rfl⟩
      rw [key]
      ext <;> simp
  · rw [key, hx]
    intro h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
