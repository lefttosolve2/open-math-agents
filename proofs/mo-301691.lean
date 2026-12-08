import OMAStatements.S_mo_301691

open OMA.S_mo_301691

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  constructor
  · intro x
    funext k
    rfl
  · refine ⟨s.sup id + 1, by omega, ?_⟩
    intro n hn x
    have hiter : ∀ m : ℕ, ∀ y : ℕ → R, ∀ j : ℕ,
        (backward^[m]) y j = y (j + m) := by
      intro m
      induction m with
      | zero =>
          intro y j
          rfl
      | succ m ih =>
          intro y j
          rw [Function.iterate_succ_apply, ih]
          rfl
    funext k
    have hnot : k + n ∉ s := by
      intro hk
      have hle : k + n ≤ s.sup id := by
        simpa using (Finset.le_sup (f := id) hk)
      omega
    rw [hiter]
    simp [projection, hnot]
