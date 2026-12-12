import OMAStatements.S_mo_449289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  constructor
  · intro n hn1 hn7
    interval_cases n <;> norm_num [OMA.S_mo_449289.g]
  constructor
  · intro n hn1 hn8
    interval_cases n <;> norm_num [OMA.S_mo_449289.f, OMA.S_mo_449289.g]
  · intro n hn1 hfin
    have hn3 : n ≤ 3 := by
      by_contra h
      have hn4 : 4 ≤ n := by omega
      have hn2 : 16 ≤ n ^ 2 := by nlinarith
      dsimp [OMA.S_mo_449289.f] at hfin
      omega
    interval_cases n <;> norm_num [OMA.S_mo_449289.f, OMA.S_mo_449289.g]
