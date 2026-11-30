import OMAStatements.S_mo_321862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · intro n hn
    have hlow : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hhigh : n ≤ 40 := (Finset.mem_Icc.mp hn).2
    interval_cases n <;> norm_num
  · intro a ha b hb heq
    have ha1 : 1 ≤ a := ha.1
    have ha40 : a ≤ 40 := ha.2
    have hb1 : 1 ≤ b := hb.1
    have hb40 : b ≤ 40 := hb.2
    interval_cases a <;> interval_cases b <;> (norm_num at heq <;> norm_num)
