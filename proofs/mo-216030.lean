import OMAStatements.S_mo_216030

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  let S := OMA.S_mo_216030.smallResidueUnits α N
  let e1 : {ab : (ZMod α)ˣ × (ZMod α)ˣ // (ab.1 * ab.2)⁻¹ ∈ S} ≃ (ZMod α)ˣ × S :=
    { toFun := fun x => (x.1.1, ⟨(x.1.1 * x.1.2)⁻¹, x.2⟩)
      invFun := fun p => ⟨(p.1, p.1⁻¹ * p.2.1⁻¹), by
        rw [← mul_assoc, mul_inv_cancel, one_mul, inv_inv]
        exact p.2.2⟩
      left_inv := fun x => by
        ext
        · rfl
        · simp [mul_assoc]
      right_inv := fun p => by
        ext
        · rfl
        · simp [mul_assoc] }
  let e2 : {ab : (ZMod α)ˣ × (ZMod α)ˣ // ab.1⁻¹ * ab.2 ∈ S} ≃ (ZMod α)ˣ × S :=
    { toFun := fun x => (x.1.1, ⟨x.1.1⁻¹ * x.1.2, x.2⟩)
      invFun := fun p => ⟨(p.1, p.1 * p.2.1), by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
        exact p.2.2⟩
      left_inv := fun x => by
        ext
        · rfl
        · simp [mul_assoc]
      right_inv := fun p => by
        ext
        · rfl
        · simp [mul_assoc] }
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_congr e1, Fintype.card_prod, Fintype.card_coe]
  · rw [Fintype.card_congr e2, Fintype.card_prod, Fintype.card_coe]
