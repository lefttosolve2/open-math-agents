import OMAStatements.S_mo_299522

open OMA.S_mo_299522

private def mkE (a b c : Bool) (i j : Fin 3) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => a
  | 0, 2 | 2, 0 => b
  | 1, 2 | 2, 1 => c
  | _, _ => false

private lemma mkE_ok : ∀ a b c : Bool,
    (∀ i : Fin 3, triangles (mkE a b c) i = 0) ∨ (∀ i : Fin 3, triangles (mkE a b c) i = 1) := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  intro E hirr hsym
  have hEq : E = mkE (E 0 1) (E 0 2) (E 1 2) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mkE, hirr] <;> try exact hsym _ _
  rw [hEq]
  exact mkE_ok (E 0 1) (E 0 2) (E 1 2)
