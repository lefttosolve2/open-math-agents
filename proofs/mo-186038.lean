import OMAStatements.S_mo_186038

-- Refines @bigdegenenergy's proof (PR #246891).
open OMA.S_mo_186038

theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨Set.Finite, ?_, ?_⟩
  · intro block x y hxy h
    have hd : (y \ x).Finite :=
      block.finite_toSet.subset fun n hn => by
        by_contra hb
        exact hn.2 ((h n hb).mpr hn.1)
    exact propext ⟨hd.of_sdiff, fun hy => hy.subset hxy⟩
  · intro h
    apply Set.infinite_univ (α := ℕ)
    rw [← h ∅ Set.univ (Set.empty_subset _)]
    exact Set.finite_empty
