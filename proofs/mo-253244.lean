import OMAStatements.S_mo_253244

open SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_253244.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ ρ z
    rw [Subgroup.mem_center_iff]
    constructor
    · intro hz
      refine ⟨fun a => ?_, fun b => ?_⟩
      · have h := congr_arg SemidirectProduct.left (hz (SemidirectProduct.inl a))
        simpa [SemidirectProduct.mul_left, SemidirectProduct.mul_right] using h
      · have h := hz (SemidirectProduct.inr b)
        exact ⟨by simpa using congr_arg SemidirectProduct.left h,
          by simpa using congr_arg SemidirectProduct.right h⟩
    · rintro ⟨ha, hb⟩ w
      ext
      · calc (w * z).left = w.left * ρ w.right z.left := rfl
          _ = w.left * z.left := by rw [(hb w.right).1]
          _ = z.left * ρ z.right w.left := ha w.left
          _ = (z * w).left := rfl
      · calc (w * z).right = w.right * z.right := rfl
          _ = z.right * w.right := (hb w.right).2
          _ = (z * w).right := rfl
  · intro A B _ _ ρ
    constructor
    · rintro ⟨e⟩
      intro b a
      have hcomm : ∀ x y : A ⋊[ρ] B, x * y = y * x := by
        intro x y
        apply e.injective
        rw [map_mul, map_mul, mul_comm]
      have h := congr_arg SemidirectProduct.left (hcomm (SemidirectProduct.inr b) (SemidirectProduct.inl a))
      simpa using h
    · intro htriv
      refine ⟨{
        toFun := fun z => (z.left, z.right)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun x y => by
          ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, htriv]
      }⟩
