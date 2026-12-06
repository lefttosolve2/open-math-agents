import OMAStatements.S_arxiv_2510_11015

open OMA.S_arxiv_2510_11015

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_11015.main := by
  intro n event time _ _ hTime initial j t
  suffices h : ∀ k : ℕ, queueLength event none initial k ≤
      queueLength event (some j) initial k from h _
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [queueLength]
    cases event k with
    | arrival => exact Nat.succ_le_succ ih
    | completion i =>
      dsimp only
      rw [if_neg (by simp)]
      split_ifs
      · simpa using le_trans (Nat.sub_le _ _) ih
      · exact Nat.sub_le_sub_right ih 1
