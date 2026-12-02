import OMAStatements.S_mo_182948

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f ⟨i, hi, hfi⟩ ⟨j, hj, hfj⟩
  by_contra h
  push Not at h
  have hconst : ∀ m ≤ n, f m = f 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← h m (by omega), ih (by omega)]
  have hij : f i = f j := (hconst i hi).trans (hconst j hj).symm
  rw [hfi, hfj] at hij
  cases hij
