import OMAStatements.S_mo_40600

open OMA.S_mo_40600

private def posetR (a b : Vertex) : Bool :=
  a == b || a == 0 || b == 1 ||
  (a == 2 && (b == 4 || b == 5 || b == 7 || b == 8 || b == 9)) ||
  (a == 3 && (b == 4 || b == 6 || b == 7 || b == 8 || b == 9)) ||
  (a == 4 && (b == 7 || b == 8)) ||
  (a == 5 && (b == 7 || b == 9)) ||
  (a == 6 && (b == 8 || b == 9))

private def posetRank (a : Vertex) : ℕ :=
  match a.val with
  | 0 => 0
  | 2 | 3 => 1
  | 4 | 5 | 6 => 2
  | 7 | 8 | 9 => 3
  | _ => 4

theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨posetR, posetRank, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine ⟨2, 3, ?_⟩
    decide +kernel
