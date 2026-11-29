import OMAStatements.S_oeis_a304321

open OMA.S_oeis_a304321

theorem OMA.solution : type_of% @OMA.S_oeis_a304321.main := by
  intro n
  by_cases h : n ≤ 39
  · interval_cases n <;> decide
  · have hs : rowTable.length = 39 := by decide
    have hn : rowTable.length ≤ n-1 := by omega
    change 0 < (rowTable[n-1]?).getD 1
    rw [List.getElem?_eq_none hn]
    decide