import OMAStatements.S_mo_253244

open OMA.S_mo_253244

open SemidirectProduct

private theorem center_condition (A B : Type*) [Group A] [Group B] (ρ : B →* MulAut A)
    (z : A ⋊[ρ] B) :
    z ∈ Subgroup.center (A ⋊[ρ] B) ↔
      (∀ a : A, a * z.left = z.left * ρ z.right a) ∧
      (∀ b : B, ρ b z.left = z.left ∧ b * z.right = z.right * b) := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun b => ⟨?_, ?_⟩⟩
    · have e := congrArg SemidirectProduct.left (h (inl a))
      change a * ρ 1 z.left = z.left * ρ z.right a at e
      rw [map_one] at e
      exact e
    · have e := congrArg SemidirectProduct.left (h (inr b))
      change 1 * ρ b z.left = z.left * ρ z.right 1 at e
      simpa only [one_mul, map_one, mul_one] using e
    · exact congrArg SemidirectProduct.right (h (inr b))
  · rintro ⟨hA, hB⟩ y
    apply SemidirectProduct.ext
    · change y.left * ρ y.right z.left = z.left * ρ z.right y.left
      rw [(hB y.right).1]
      exact hA y.left
    · exact (hB y.right).2

theorem OMA.solution : type_of% @OMA.S_mo_253244.main := by
  refine ⟨center_condition, ?_⟩
  intro A B _ _ ρ
  constructor
  · rintro ⟨e⟩ b a
    have hz : (inr b : A ⋊[ρ] B) ∈ Subgroup.center (A ⋊[ρ] B) :=
      Subgroup.mem_center_iff.mpr fun x => e.injective (by simp only [map_mul, mul_comm])
    have ha := ((center_condition A B ρ (inr b)).mp hz).1 a
    simpa using ha.symm
  · intro h
    have he : ρ = 1 := by
      ext b a
      exact h b a
    subst ρ
    exact ⟨SemidirectProduct.mulEquivProd⟩
