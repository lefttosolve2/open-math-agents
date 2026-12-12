import OMAStatements.S_mo_242487

theorem OMA.solution : type_of% @OMA.S_mo_242487.main := by
  classical
  intro R
  by_cases h : {i | ∃ w, R i w = true}.Finite
  · exact .inl ⟨h.toFinset.toList, h.toFinset.nodup_toList, fun i => by simp⟩
  · exact .inr ⟨Nat.nth _, Nat.nth_injective h, fun i => (Set.ext_iff.1 (Nat.range_nth_of_infinite h) i).symm, fun m i _ => decide (Nat.nth (fun i => ∃ w, R i w) m = i), fun m i => by simp⟩
