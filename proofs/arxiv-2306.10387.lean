import OMAStatements.S_arxiv_2306_10387

/-!
The statement fails for `n = 0`, `k = 3`. The base is then empty, so any two members of an
externally saturated family have the same (empty) trace on the base and are therefore equal: such a
family has at most one member, and cannot have `k - 1 = 2` members.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_10387.main) := by
  intro h
  obtain ⟨⟨N, _, F, ⟨A, _, _, _, hinj⟩, hcard⟩, _⟩ := h 0 3 (by norm_num)
  have hbase : OMA.S_arxiv_2306_10387.Base 0 N = ∅ := by
    unfold OMA.S_arxiv_2306_10387.Base
    exact Finset.filter_false_of_mem fun x _ => Nat.not_lt_zero _
  have hle : F.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun X hX Y hY => hinj X hX Y hY ?_
    rw [hbase, Finset.inter_empty, Finset.inter_empty]
  omega
