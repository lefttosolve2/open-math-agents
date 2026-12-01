import OMAStatements.S_oeis_a145027

open OMA.S_oeis_a145027 in
theorem OMA.solution : type_of% @OMA.S_oeis_a145027.main := by
  intro H n hn
  have v5 : A000382 5 = 11 := by decide
  have v6 : A000382 6 = 20 := by decide
  have v7 : A000382 7 = 36 := by decide
  have v8 : A000382 8 = 65 := by decide
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | rfl | h7
    · rw [v6, v5]; decide
    · rw [v7, v6]; decide
    · rw [v8, v7]; decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have ha : a (m + 7) = a (m + 6) + a (m + 5) + a (m + 4) := rfl
      have i6 := ih (m + 6) (by omega) (by omega)
      have i5 := ih (m + 5) (by omega) (by omega)
      have i4 := ih (m + 4) (by omega) (by omega)
      have h9 : A000382 (m + 9) = A000382 (m + 8) + A000382 (m + 7) + A000382 (m + 6) - 2 := by
        have := H (m + 9) (by omega); simpa using this
      have h8 : A000382 (m + 8) = A000382 (m + 7) + A000382 (m + 6) + A000382 (m + 5) - 2 := by
        have := H (m + 8) (by omega); simpa using this
      rw [ha]
      push_cast
      rw [i6, i5, i4]
      simp only [show m + 7 + 2 = m + 9 by omega, show m + 7 + 1 = m + 8 by omega,
        show m + 6 + 2 = m + 8 by omega, show m + 6 + 1 = m + 7 by omega,
        show m + 5 + 2 = m + 7 by omega, show m + 5 + 1 = m + 6 by omega,
        show m + 4 + 2 = m + 6 by omega, show m + 4 + 1 = m + 5 by omega]
      linarith
