import OMAStatements.S_mo_338173

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z
  have key : ∀ k : ℕ, OMA.S_mo_338173.P (x + y + z) (x * y + x * z + y * z) (x * y * z) k
      = x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ =>
        show x + y + z = _
        ring
      | 1, _ =>
        show (x + y + z) ^ 2 - 2 * (x * y + x * z + y * z) = _
        ring
      | 2, _ =>
        show (x + y + z) ^ 3 - 3 * (x + y + z) * (x * y + x * z + y * z) + 3 * (x * y * z) = _
        ring
      | k + 3, ih =>
        rw [OMA.S_mo_338173.P, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
        ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact key m
