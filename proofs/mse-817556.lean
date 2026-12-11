import OMAStatements.S_mse_817556
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_817556.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 * p) p p _
  rw [Nat.mul_mod_left, Nat.mod_self, Nat.mul_div_cancel _ hp.pos, Nat.div_self hp.pos] at h
  simpa using h
