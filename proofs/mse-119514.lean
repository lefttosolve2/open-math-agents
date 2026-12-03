import OMAStatements.S_mse_119514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_119514.main := by
  intro m n hm hn hg
  have h := Nat.totient_gcd_mul_totient_mul m n
  have hg0 : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
  have hg1 : 1 < Nat.gcd m n := by omega
  have hlt : Nat.totient (Nat.gcd m n) < Nat.gcd m n := Nat.totient_lt _ hg1
  have hpos : 0 < Nat.totient (Nat.gcd m n) := Nat.totient_pos.mpr hg0
  have hpm : 0 < Nat.totient m * Nat.totient n := Nat.mul_pos (Nat.totient_pos.mpr hm) (Nat.totient_pos.mpr hn)
  by_contra hle
  push_neg at hle
  nlinarith [Nat.mul_le_mul_left (Nat.totient (Nat.gcd m n)) hle, Nat.mul_lt_mul_of_pos_right hlt hpm]
