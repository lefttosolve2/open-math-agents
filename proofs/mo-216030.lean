import OMAStatements.S_mo_216030

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  constructor
  · let S := OMA.S_mo_216030.smallResidueUnits α N
    let e : {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) // (ab.1 * ab.2)⁻¹ ∈ S} ≃
        (ZMod α)ˣ × {s // s ∈ S} :=
      { toFun := fun ab => (ab.1.1, ⟨(ab.1.1 * ab.1.2)⁻¹, ab.2⟩)
        invFun := fun p => ⟨(p.1, p.1⁻¹ * p.2.1⁻¹), by
          have h : (p.1 * (p.1⁻¹ * p.2.1⁻¹))⁻¹ = p.2.1 := by group
          show (p.1 * (p.1⁻¹ * p.2.1⁻¹))⁻¹ ∈ S
          rw [h]
          exact p.2.2⟩
        left_inv := fun ab => by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · show ab.1.1⁻¹ * ((ab.1.1 * ab.1.2)⁻¹)⁻¹ = ab.1.2
            group
        right_inv := fun p => by
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            show (p.1 * (p.1⁻¹ * p.2.1⁻¹))⁻¹ = p.2.1
            group }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  · let S := OMA.S_mo_216030.smallResidueUnits α N
    let e : {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) // ab.1⁻¹ * ab.2 ∈ S} ≃
        (ZMod α)ˣ × {s // s ∈ S} :=
      { toFun := fun ab => (ab.1.1, ⟨ab.1.1⁻¹ * ab.1.2, ab.2⟩)
        invFun := fun p => ⟨(p.1, p.1 * p.2.1), by
          have h : p.1⁻¹ * (p.1 * p.2.1) = p.2.1 := by group
          show p.1⁻¹ * (p.1 * p.2.1) ∈ S
          rw [h]
          exact p.2.2⟩
        left_inv := fun ab => by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · show ab.1.1 * (ab.1.1⁻¹ * ab.1.2) = ab.1.2
            group
        right_inv := fun p => by
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            show p.1⁻¹ * (p.1 * p.2.1) = p.2.1
            group }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
