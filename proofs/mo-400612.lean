import OMAStatements.S_mo_400612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m h2n hn25 h1m hdiv
  by_contra hlt
  have hmn : m ≤ n := Nat.le_of_not_gt hlt
  have hm25 : m ≤ 25 := hmn.trans hn25
  interval_cases n <;> interval_cases m <;> norm_num at hdiv
