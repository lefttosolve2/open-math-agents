import OMAStatements.S_mse_674540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_674540.main := by
  intro a b ha hb
  obtain ⟨c, rfl⟩ := hb
  have hc : c + c = 2 * c := by ring
  rw [hc, Nat.mul_div_cancel_left c (by norm_num : 0 < 2)]
  have h2 : Nat.Coprime 2 a := Nat.coprime_two_left.mpr ha
  rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel c h2, Nat.gcd_comm]
