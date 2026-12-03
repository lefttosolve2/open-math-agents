import OMAStatements.S_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n hstep i
  have balance : ∀ k ≤ n, (∑ j ∈ Finset.range k, flow i (start + j + 1)) =
      charge i start - charge i (start + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      rw [← Nat.add_assoc start k 1, hstep i k (Nat.lt_of_succ_le hk)]
      abel
  exact ⟨balance n le_rfl, fun h => by rw [balance n le_rfl, h, sub_self]⟩
