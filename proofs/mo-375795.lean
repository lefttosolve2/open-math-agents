import OMAStatements.S_mo_375795
open OMA.S_mo_375795

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  have hb : ∀ (a b c : Bool), 2 ≤ a.toNat + b.toNat + c.toNat ↔
      (a || b) = true ∧ (a || c) = true ∧ (b || c) = true := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  have hw : ∀ (a b c : Bool), a.toNat + b.toNat + c.toNat ≤ 1 ↔
      (!a || !b) = true ∧ (!a || !c) = true ∧ (!b || !c) = true := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  simp only [feasible, cnf, blackCount, hb, hw]