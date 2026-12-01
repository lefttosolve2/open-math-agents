import OMAStatements.S_mo_40600

open OMA.S_mo_40600
private def rel (a b : Vertex) : Bool :=
  a == b || a == 0 || b == 1 || (match a.val with
  | 2 => b == 4 || b == 5 || b == 7 || b == 8 || b == 9
  | 3 => b == 4 || b == 6 || b == 7 || b == 8 || b == 9
  | 4 => b == 8 || b == 9
  | 5 => b == 7 || b == 8
  | 6 => b == 7 || b == 9
  | _ => false)
private def rk (a : Vertex) : Nat := match a.val with
  | 0 => 0
  | 1 => 4
  | 2 | 3 => 1
  | 4 | 5 | 6 => 2
  | _ => 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨rel, rk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 2, 3, ?_⟩ <;> decide +kernel
