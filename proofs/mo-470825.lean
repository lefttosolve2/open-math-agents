import OMAStatements.S_mo_470825

open OMA.S_mo_470825
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_470825.main := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro x g hg
    rw [ZMod.pow_card] at hg
    rw [hg, one_mul]
  · intro h
    let f : (ZMod p)[X] := X ^ p - 1
    have hz := AdjoinRoot.mk_self (f := f)
    change AdjoinRoot.mk f (X ^ p - 1) = 0 at hz
    rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X] at hz
    have hr : AdjoinRoot.root f ^ p = 1 := sub_eq_zero.mp hz
    have he := h (AdjoinRoot.root f) hr
    simp only [map_one, mul_one] at he
    have hm : AdjoinRoot.mk f X = AdjoinRoot.mk f 1 := by
      rw [AdjoinRoot.mk_X, map_one]
      exact he
    have hd := AdjoinRoot.mk_eq_mk.mp hm
    have hn : (X - 1 : (ZMod p)[X]) ≠ 0 := by
      simpa only [C_1] using (X_sub_C_ne_zero (1 : ZMod p))
    have hl := natDegree_le_of_dvd hd hn
    change (X ^ p - 1 : (ZMod p)[X]).natDegree ≤ _ at hl
    rw [← C_1, natDegree_X_pow_sub_C, natDegree_X_sub_C] at hl
    exact (not_le_of_gt hp.one_lt) hl
