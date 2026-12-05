import OMAStatements.S_arxiv_2611_18946

namespace OMA.P_arxiv_2611_18946

theorem solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n hrec i
  have hsum : (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
      charge i start - charge i (start + n) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have ih' := ih (fun j k hk => hrec j k (Nat.lt_succ_of_lt hk))
      rw [Finset.sum_range_succ, ih']
      have hm := hrec i m (Nat.lt_succ_self m)
      have hidx : start + (m + 1) = start + m + 1 := by omega
      rw [hidx]
      linarith
  exact ⟨hsum, fun h => by rw [hsum, h, sub_self]⟩

end OMA.P_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main :=
  OMA.P_arxiv_2611_18946.solution
