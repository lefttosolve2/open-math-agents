import OMAStatements.S_mse_1971626
import Mathlib

open OMA.S_mse_1971626

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn hu
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · -- n = 2 m
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hmo
    · exact ⟨k, by omega⟩
    · exfalso
      have h1 : (2 * m).totient = m.totient := by
        rw [Nat.totient_mul (Nat.coprime_two_left.mpr hmo)]
        simp
      have := hu m (by rw [hm, ← two_mul, h1])
      omega
  · exfalso
    have h1 : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul (Nat.coprime_two_left.mpr hodd)]
      simp
    have := hu (2 * n) h1
    omega
