import OMAStatements.S_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n recurrence i
  have telescopes : ∀ m : ℕ,
      (∀ k, k < m → charge i (start + k + 1) =
        charge i (start + k) - flow i (start + k + 1)) →
      (∑ k ∈ Finset.range m, flow i (start + k + 1)) =
        charge i start - charge i (start + m) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro step
        rw [Finset.sum_range_succ,
          ih (fun k hk => step k (Nat.lt_trans hk (Nat.lt_succ_self m)))]
        change _ = charge i start - charge i (start + m + 1)
        rw [step m (Nat.lt_succ_self m)]
        ring
  have total := telescopes n (recurrence i)
  refine ⟨total, ?_⟩
  intro terminal
  rw [total, terminal, sub_self]
