import OMAStatements.S_mo_219057

open OMA.S_mo_219057

theorem OMA.solution : type_of% @OMA.S_mo_219057.main := by
  intro n rows x
  induction rows with
  | nil => simp [scan]
  | cons row rows ih =>
      by_cases h : inHalfspace x row
      · simpa [scan, h, Nat.succ_le_succ_iff] using ih
      · simp [scan, h]
