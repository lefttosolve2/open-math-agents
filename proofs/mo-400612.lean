import OMAStatements.S_mo_400612
import Mathlib

open OMA.S_mo_400612

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn hn' hm hd
  by_contra h
  push_neg at h
  have hm' : m ≤ 25 := by omega
  interval_cases n <;> interval_cases m <;> revert hd <;> decide +kernel
