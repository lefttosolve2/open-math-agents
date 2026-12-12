import OMAStatements.S_mo_338173

open OMA.S_mo_338173

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  clear hn
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [P]
    | 1 => simp only [P]; ring
    | 2 => simp only [P]; ring
    | k + 3 =>
      rw [P, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      simp only [pow_succ' _ (k + 3), pow_succ' _ (k + 2), pow_succ' _ (k + 1)]
      ring
