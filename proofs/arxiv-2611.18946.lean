import OMAStatements.S_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n hrec i
  have key : ∀ m, m ≤ n → (∑ k ∈ Finset.range m, flow i (start + k + 1)) =
      charge i start - charge i (start + m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), show start + (m + 1) = start + m + 1 by ring,
        hrec i m (by omega)]
      ring
  refine ⟨key n le_rfl, fun h => ?_⟩
  rw [key n le_rfl, h, sub_self]
