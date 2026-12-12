import OMAStatements.S_mse_2267456
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2267456.main := by
  intro p n hp
  haveI := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := p) (p := p)
  rwa [Nat.mod_self, Nat.div_self hp.pos, Nat.choose_zero_right, Nat.choose_one_right, one_mul] at h
