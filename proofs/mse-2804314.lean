import OMAStatements.S_mse_2804314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2804314.main := by
  intro n k hk hkn
  exact Nat.Prime.dvd_choose_pow Nat.prime_three hk.ne' hkn.ne
