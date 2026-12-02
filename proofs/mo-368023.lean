import OMAStatements.S_mo_368023

open scoped Complex

theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  let d (a b c : ZMod 2) : ℂˣ := if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1
  have hz : (0 : ZMod 2) ≠ 1 := by decide
  have ho : (1 : ZMod 2) + 1 = 0 := by decide
  have rep : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  refine ⟨d, ?_, ?_, ?_⟩
  · intro a b c x
    rcases rep a with rfl | rfl <;> rcases rep b with rfl | rfl <;>
    rcases rep c with rfl | rfl <;> rcases rep x with rfl | rfl <;> simp [d, hz, ho]
  · intro a b c
    rcases rep a with rfl | rfl <;> rcases rep b with rfl | rfl <;>
    rcases rep c with rfl | rfl <;> simp [d, hz]
  · rintro ⟨e, he⟩
    have h₁ := he 1 1 1
    simp [d, hz, ho] at h₁
    have h₂ := he 1 0 1
    simp [d] at h₂
    have hzero : e 1 0 = e 0 1 := by
      have h := congrArg (fun u : ℂˣ => u * e 1 0) h₂
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    rw [hzero] at h₁
    have hn : (-1 : ℂˣ) = 1 := by simpa [mul_assoc, mul_comm, mul_left_comm] using h₁
    have hn' := congrArg (fun u : ℂˣ => (u : ℂ)) hn
    norm_num at hn'
