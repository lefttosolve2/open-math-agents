import OMAStatements.S_mo_216030

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N hα
  classical
  let G := (ZMod α)ˣ
  letI : CommGroup G := inferInstanceAs (CommGroup (ZMod α)ˣ)
  let S : Finset G := S_mo_216030.smallResidueUnits α N
  let e₁ : {ab : G × G // (ab.1 * ab.2)⁻¹ ∈ S} ≃ G × ↥S :=
    { toFun := fun x => (x.1.1, ⟨(x.1.1 * x.1.2)⁻¹, x.2⟩)
      invFun := fun x => ⟨(x.1, x.1⁻¹ * x.2.1⁻¹), by simpa only [mul_inv_cancel_left, inv_inv] using x.2.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp
          simp
      right_inv := by
        intro x
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          dsimp
          simp }
  let e₂ : {ab : G × G // ab.1⁻¹ * ab.2 ∈ S} ≃ G × ↥S :=
    { toFun := fun x => (x.1.1, ⟨x.1.1⁻¹ * x.1.2, x.2⟩)
      invFun := fun x => ⟨(x.1, x.1 * x.2.1), by simpa only [inv_mul_cancel_left] using x.2.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp
          simp
      right_inv := by
        intro x
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          dsimp
          simp }
  constructor
  · change Fintype.card {ab : G × G // (ab.1 * ab.2)⁻¹ ∈ S} = Fintype.card G * S.card
    rw [Fintype.card_congr e₁, Fintype.card_prod, Fintype.card_coe]
  · change Fintype.card {ab : G × G // ab.1⁻¹ * ab.2 ∈ S} = Fintype.card G * S.card
    rw [Fintype.card_congr e₂, Fintype.card_prod, Fintype.card_coe]
