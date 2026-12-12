import OMAStatements.S_mse_3659559
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3659559.main := by
  intro p _ hodd h
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hm⟩ := hodd
  have h16 : p ^ 2 % 16 = (p % 16) ^ 2 % 16 := Nat.pow_mod p 2 16
  have hlt : p % 16 < 16 := Nat.mod_lt _ (by norm_num)
  generalize hr : p % 16 = r at h16 hlt
  generalize hP : p ^ 2 = P at h16 hk
  interval_cases r <;> norm_num at h16 <;> omega
