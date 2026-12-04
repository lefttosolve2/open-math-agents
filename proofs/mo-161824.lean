import OMAStatements.S_mo_161824
import Mathlib

-- Order of an integer Hadamard matrix larger than 2 is divisible by 4:
-- this is Mathlib's Matrix.IsHadamard.four_dvd_card.

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hA hn
  have h := Matrix.IsHadamard.four_dvd_card hA (by simpa using hn)
  simpa using h
