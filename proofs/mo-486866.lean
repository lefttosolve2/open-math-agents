import OMAStatements.S_mo_486866

def OMA.e486866 : Bool × Bool ≃ Bool × Bool where
  toFun x := (x.2, xor x.1 x.2)
  invFun y := (xor y.1 y.2, y.1)
  left_inv x := by cases x with | mk a b => cases a <;> cases b <;> rfl
  right_inv y := by cases y with | mk a b => cases a <;> cases b <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_486866.main := by
  refine ⟨id, (!·), ⟨OMA.e486866, ?_⟩, ?_⟩
  · intro x
    cases x with | mk a b => cases a <;> cases b <;> rfl
  · rintro ⟨e, he⟩
    have h := he true
    simp only [id] at h
    cases hc : e true <;> rw [hc] at h <;> simp at h
