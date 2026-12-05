import OMAStatements.S_mo_457939

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  obtain ⟨i, hiN, hfi⟩ := neg N
  obtain ⟨j, hji, hfj⟩ := pos i
  have key : ∀ d : ℕ, 0 ≤ f (i + d) → ∃ k ≥ N, f k = 0 := by
    intro d
    induction d with
    | zero =>
      intro h
      exact absurd (show 0 ≤ f i from h) (not_le.mpr hfi)
    | succ d ih =>
      intro h
      by_cases hd : 0 ≤ f (i + d)
      · exact ih hd
      · have h1 := step (i + d)
        have h2 : f (i + (d + 1)) = f (i + d + 1) := rfl
        refine ⟨i + (d + 1), by omega, ?_⟩
        omega
  have hj : i + (j - i) = j := by omega
  exact key (j - i) (by rw [hj]; exact hfj.le)
