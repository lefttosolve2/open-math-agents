import OMAStatements.S_mo_144206

namespace OMA.P_mo_144206

open OMA.S_mo_144206

theorem solution : eps ≠ 0 ∧ eps*eps = 0 ∧
  (∀ x : A, eps*x=0 ↔ ∃ y : A, eps*y=x) ∧
  (∀ x : A, x.fst=1 → eps*x ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congr_arg TrivSqZeroExt.snd h
    simp [eps] at this
  · simp [eps]
  · intro x
    constructor
    · intro h
      have h1 := congr_arg TrivSqZeroExt.snd h
      simp [eps] at h1
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      ext <;> simp [eps, h1]
    · rintro ⟨y, rfl⟩
      rw [← mul_assoc]
      simp [eps]
  · intro x hx h
    have := congr_arg TrivSqZeroExt.snd h
    simp [eps, hx] at this

end OMA.P_mo_144206

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := OMA.P_mo_144206.solution
