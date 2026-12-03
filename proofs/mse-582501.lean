import OMAStatements.S_mse_582501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_582501.main := by
  intro x y z h
  obtain ⟨a, ha⟩ := Int.even_mul_succ_self x
  obtain ⟨b, hb⟩ := Int.even_mul_succ_self y
  obtain ⟨c, hc⟩ := Int.even_mul_succ_self z
  have e : x ^ 2 + y ^ 2 + z ^ 2 + 3 * (x + y + z) + 5 = 2 * (a + b + c) + 2 * (x + y + z) + 5 := by nlinarith [ha, hb, hc]
  omega
