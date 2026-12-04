import OMAStatements.S_mo_343127
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343127.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩
    apply Prod.ext
    · change (a+c)+(b+d) = (a+b)+(c+d)
      ac_rfl
    · rfl
  · rintro ⟨a,b⟩
    change (a+b+b,b) = (a,b)
    rw [CharTwo.add_cancel_right]
  · intro x
    rfl
  · rintro ⟨a,b⟩ h
    change b = 0 at h
    simp [h]
  · rintro ⟨a,b⟩ h
    change b = 1 at h
    intro he
    have h₁ := congrArg Prod.fst he
    change a+b = a at h₁
    have h₀ : b = 0 := add_left_cancel (h₁.trans (add_zero a).symm)
    exact one_ne_zero (h.symm.trans h₀)
