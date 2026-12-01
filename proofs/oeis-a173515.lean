import OMAStatements.S_oeis_a173515
import Mathlib

open OMA.S_oeis_a173515

theorem OMA.solution : type_of% @OMA.S_oeis_a173515.main := by
  intro N
  let t := N + 1
  have htpos : 0 < t := by omega
  have htself : t ≤ t ^ 3 := le_self_pow htpos (by norm_num)
  refine ⟨t ^ 3, by omega, 6 * t, 8 * t, 9 * t, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (by norm_num) htpos
  · exact Nat.mul_pos (by norm_num) htpos
  · exact Nat.mul_pos (by norm_num) htpos
  · ring
