import OMAStatements.S_mo_338173

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z n hn
  have haux : ∀ k : ℕ,
      OMA.S_mo_338173.P (x + y + z) (x * y + x * z + y * z) (x * y * z) k =
        x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [OMA.S_mo_338173.P]
      | 1 => simp [OMA.S_mo_338173.P]; ring
      | 2 => simp [OMA.S_mo_338173.P]; ring
      | m + 3 =>
        simp only [OMA.S_mo_338173.P]
        rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
        ring
  have h := haux (n - 1)
  rwa [Nat.sub_add_cancel hn] at h
