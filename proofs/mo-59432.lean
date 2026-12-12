import OMAStatements.S_mo_59432

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A h
  refine ⟨by simpa [two_mul] using cauchy_davenport_add_of_linearOrder_isCancelAdd h h, ?_⟩
  let f := Sym2.lift ⟨fun a b : ℤ => a + b, add_comm⟩
  have sub : A + A ⊆ A.sym2.image f := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact Finset.mem_image.mpr ⟨s(a,b), Finset.mk_mem_sym2_iff.mpr ⟨ha,hb⟩, rfl⟩
  calc
    _ ≤ 2 * A.sym2.card := Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_image_le)
    _ ≤ _ := by
      simpa [Finset.card_sym2, Nat.choose_two_right, Nat.mul_comm] using
        Nat.div_mul_le_self ((A.card+1)*A.card) 2
