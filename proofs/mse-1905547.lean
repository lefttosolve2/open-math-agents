import OMAStatements.S_mse_1905547
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1905547.main := by
  intro p hp hp3 x hx
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff] at hx ⊢
  push_cast at hx ⊢
  have hy0 : (x : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hx
    simp at hx
  have hf := ZMod.pow_card_sub_one_eq_one hy0
  have hk : p - 1 = 3 * (p / 3) + 1 := by omega
  rw [hk, pow_succ, pow_mul, hx, one_pow, one_mul] at hf
  exact hf
