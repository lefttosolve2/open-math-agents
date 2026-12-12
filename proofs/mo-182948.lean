import OMAStatements.S_mo_182948

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f ⟨i, hi, htrue⟩ ⟨j, hj, hfalse⟩
  by_contra hnone
  have hstep : ∀ k, k < n → f k = f (k + 1) := by
    intro k hk
    by_contra h
    exact hnone ⟨k, hk, h⟩
  have hconst : ∀ k, k ≤ n → f k = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hs := hstep k (by omega)
      exact hs.symm.trans (ih (by omega))
  have h1 := hconst i hi
  have h2 := hconst j hj
  rw [htrue] at h1
  rw [hfalse] at h2
  simp_all