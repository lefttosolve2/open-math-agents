import OMAStatements.S_mo_314219

open OMA.S_mo_314219

theorem OMA.solution : type_of% @OMA.S_mo_314219.main := by
  intro m hm n hn
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm4 : m ≤ 4 := (Finset.mem_Icc.mp hm).2
  have hn8 : n < 8 := Finset.mem_range.mp hn
  have hn7 : n ≤ 7 := by omega
  interval_cases m <;> interval_cases n <;> decide +kernel
