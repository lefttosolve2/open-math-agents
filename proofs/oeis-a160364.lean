import OMAStatements.S_oeis_a160364

open OMA.S_oeis_a160364 in
theorem OMA.solution : type_of% @OMA.S_oeis_a160364.main := by
  intro hdrop n
  suffices h : ∀ s n : ℕ, weight n + cosets n ≤ s → ∃ k : ℕ, step^[k] n = 0 from
    h (weight n + cosets n) n le_rfl
  intro s
  induction s with
  | zero =>
    intro n hs
    by_cases hn : n = 0
    · exact ⟨0, by simp [hn]⟩
    · obtain ⟨k, hk⟩ := hdrop n (Nat.pos_of_ne_zero hn)
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | succ s ih =>
    intro n hs
    by_cases hn : n = 0
    · exact ⟨0, by simp [hn]⟩
    · obtain ⟨k1, hk1⟩ := hdrop n (Nat.pos_of_ne_zero hn)
      have hlt : weight (step^[k1] n) + cosets (step^[k1] n) ≤ s := by
        rcases hk1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      obtain ⟨k2, hk2⟩ := ih (step^[k1] n) hlt
      exact ⟨k2 + k1, by rw [Function.iterate_add_apply, hk2]⟩
