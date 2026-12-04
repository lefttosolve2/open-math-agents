import OMAStatements.S_mo_253244

open SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_253244.main := by
  constructor
  · intro A B _ _ ρ z
    rw [Subgroup.mem_center_iff]
    constructor
    · intro hz
      exact ⟨fun a => by simpa using congrArg SemidirectProduct.left (hz (inl a)),
        fun b => ⟨by simpa using congrArg SemidirectProduct.left (hz (inr b)),
          by simpa using congrArg SemidirectProduct.right (hz (inr b))⟩⟩
    · rintro ⟨hA,hB⟩ x
      apply SemidirectProduct.ext
      · simpa [(hB x.right).1] using hA x.left
      · exact (hB x.right).2
  · intro A B _ _ ρ
    constructor
    · rintro ⟨e⟩ b a
      have h (x y : A ⋊[ρ] B) : x*y = y*x := e.injective (by simp [mul_comm])
      simpa using congrArg SemidirectProduct.left (h (inr b) (inl a))
    · intro h
      refine ⟨{ toFun := fun x => (x.left,x.right)
                invFun := fun x => ⟨x.1,x.2⟩
                left_inv := fun x => by cases x; rfl
                right_inv := fun x => by cases x; rfl
                map_mul' := fun x y => ?_ }⟩
      exact Prod.ext (by simp [h]) rfl
