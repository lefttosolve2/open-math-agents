import OMAStatements.S_mo_338173

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z
  have key : ∀ k, OMA.S_mo_338173.P (x + y + z) (x * y + x * z + y * z) (x * y * z) k
      = x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => simp [OMA.S_mo_338173.P]
      | 1, _ => simp [OMA.S_mo_338173.P]; ring
      | 2, _ => simp [OMA.S_mo_338173.P]; ring
      | k + 3, ih =>
        rw [OMA.S_mo_338173.P, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
        ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using key m
