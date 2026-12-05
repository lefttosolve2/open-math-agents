import OMAStatements.S_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n h i
  have ht : (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
      charge i start - charge i (start + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hp := ih (fun i k hk => h i k (by omega))
      have hs := h i n (by omega)
      simpa [Nat.add_assoc] using (show
        (∑ k ∈ Finset.range n, flow i (start + k + 1)) + flow i (start + n + 1) =
          charge i start - charge i (start + n + 1) by linarith)
  exact ⟨ht, fun hc => by rw [ht, hc]; ring⟩