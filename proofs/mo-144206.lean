import OMAStatements.S_mo_144206
import Mathlib

open OMA.S_mo_144206 in
theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have key : ∀ x : A, (eps*x).fst = 0 ∧ (eps*x).snd = x.fst := by
    intro x
    simp [eps, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp [eps] at this
  · ext <;> simp [(key eps).1, (key eps).2, eps]
  · intro x
    constructor
    · intro h
      have h2 := (key x).2
      rw [h] at h2
      simp at h2
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      ext
      · rw [(key _).1]; exact h2
      · rw [(key _).2]; simp
    · rintro ⟨y, rfl⟩
      ext
      · rw [(key _).1]; simp [(key y).1]
      · rw [(key _).2]; simp [(key y).1]
  · intro x hx h
    have h2 := (key x).2
    rw [h, hx] at h2
    simp at h2
