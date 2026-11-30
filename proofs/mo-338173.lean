import OMAStatements.S_mo_338173

open OMA.S_mo_338173

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z n hn
  have h : ∀ k : ℕ, P (x + y + z) (x * y + x * z + y * z) (x * y * z) k =
      x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | _ | k
      · dsimp only [P]; ring
      · dsimp only [P]; ring
      · dsimp only [P]; ring
      · dsimp only [P]; rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
        simp only [pow_add, pow_one]; ring
  rw [h (n - 1), Nat.sub_add_cancel hn]
