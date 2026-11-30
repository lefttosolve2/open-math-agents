import OMAStatements.S_mo_59432

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  constructor
  · have h := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hA
    omega
  · have hsub : A + A ⊆ A.sym2.image
        (Sym2.lift ⟨fun a b : ℤ => a + b, fun a b => add_comm a b⟩) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      exact Finset.mem_image.mpr ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, rfl⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_sym2, Nat.choose_two_right] at h1
    have h2 : (A.card + 1) * (A.card + 1 - 1) / 2 * 2 ≤ (A.card + 1) * (A.card + 1 - 1) :=
      Nat.div_mul_le_self _ _
    have e : A.card + 1 - 1 = A.card := by omega
    rw [e] at h1 h2
    calc 2 * (A + A).card ≤ 2 * ((A.card + 1) * A.card / 2) := Nat.mul_le_mul_left 2 h1
      _ = (A.card + 1) * A.card / 2 * 2 := Nat.mul_comm _ _
      _ ≤ (A.card + 1) * A.card := h2
      _ = A.card * (A.card + 1) := Nat.mul_comm _ _
