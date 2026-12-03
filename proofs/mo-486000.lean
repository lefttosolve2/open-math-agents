import OMAStatements.S_mo_486000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486000.main := by
  intro p hp hp5 h
  obtain ⟨x, y, z, hxyz, he⟩ := h p hp (by omega)
  haveI := Fact.mk hp
  have hx : x ≠ 0 := by intro h0; apply hxyz; simp [h0]
  have hy : y ≠ 0 := by intro h0; apply hxyz; simp [h0]
  have hz : z ≠ 0 := by intro h0; apply hxyz; simp [h0]
  rw [ZMod.pow_card_sub_one_eq_one hx, ZMod.pow_card_sub_one_eq_one hy,
    ZMod.pow_card_sub_one_eq_one hz] at he
  have h1 : (1 : ZMod p) = 0 := by linear_combination he
  exact one_ne_zero h1
