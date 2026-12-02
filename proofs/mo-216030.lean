import OMAStatements.S_mo_216030

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  constructor
  · let e : {ab : (ZMod α)ˣ × (ZMod α)ˣ //
        (ab.1 * ab.2)⁻¹ ∈ OMA.S_mo_216030.smallResidueUnits α N} ≃
        (ZMod α)ˣ × {s : (ZMod α)ˣ // s ∈ OMA.S_mo_216030.smallResidueUnits α N} :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨a, ⟨(a * b)⁻¹, h⟩⟩
        invFun := fun ⟨a, ⟨s, h⟩⟩ => ⟨⟨a, a⁻¹ * s⁻¹⟩, by simpa [mul_assoc] using h⟩
        left_inv := fun ⟨⟨a, b⟩, _⟩ => Subtype.ext (Prod.ext rfl (by simp [mul_assoc]))
        right_inv := fun ⟨a, ⟨s, _⟩⟩ => Prod.ext rfl (Subtype.ext (by simp [mul_assoc])) }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  · let e : {ab : (ZMod α)ˣ × (ZMod α)ˣ //
        ab.1⁻¹ * ab.2 ∈ OMA.S_mo_216030.smallResidueUnits α N} ≃
        (ZMod α)ˣ × {s : (ZMod α)ˣ // s ∈ OMA.S_mo_216030.smallResidueUnits α N} :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨a, ⟨a⁻¹ * b, h⟩⟩
        invFun := fun ⟨a, ⟨s, h⟩⟩ => ⟨⟨a, a * s⟩, by simpa [mul_assoc] using h⟩
        left_inv := fun ⟨⟨a, b⟩, _⟩ => Subtype.ext (Prod.ext rfl (by simp [mul_assoc]))
        right_inv := fun ⟨a, ⟨s, _⟩⟩ => Prod.ext rfl (Subtype.ext (by simp [mul_assoc])) }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
