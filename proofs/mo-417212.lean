import OMAStatements.S_mo_417212

theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, hab⟩ h1
    omega
  · intro h
    have key : ∀ n : ℕ, n ≠ 1 → ∃ a b : ℕ, n = 2*a + 3*b := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        rcases n with _ | _ | _ | _ | k
        · exact ⟨0, 0, by ring⟩
        · exact absurd rfl hn
        · exact ⟨1, 0, by ring⟩
        · exact ⟨0, 1, by ring⟩
        · have hlt : k+2 < k+4 := by omega
          have hne : k+2 ≠ 1 := by omega
          obtain ⟨a, b, hab⟩ := ih (k+2) hlt hne
          exact ⟨a+1, b, by omega⟩
    exact key n h
