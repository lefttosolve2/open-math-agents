import OMAStatements.S_mo_40121

open OMA.S_mo_40121

/-- Removing one successor from both arguments preserves membership. -/
private lemma step (a b : ℕ) : a + 1 ∈ elements (b + 1) ↔ a ∈ elements b := by
  induction b with
  | zero => simp [elements]
  | succ b ih =>
    change a + 1 ∈ insert (b + 1) (elements (b + 1)) ↔ a ∈ insert b (elements b)
    simp only [Finset.mem_insert, Nat.succ.injEq, ih]

theorem OMA.solution : type_of% @OMA.S_mo_40121.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    induction c with
    | zero => simp [elements]
    | succ c ih =>
      intro hab hbc
      obtain rfl | hbc := Finset.mem_insert.mp hbc
      · exact Finset.mem_insert_of_mem hab
      · exact Finset.mem_insert_of_mem (ih hab hbc)
  · intro a
    induction a with
    | zero => simp [elements]
    | succ a ih => exact fun h => ih ((step a a).1 h)
  · intro a
    induction a with
    | zero => simp [elements]
    | succ a ih =>
      intro b hab hba
      cases b with
      | zero => simp [elements] at hab
      | succ b => exact ih b ((step a b).1 hab) ((step b a).1 hba)
