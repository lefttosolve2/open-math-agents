import OMAStatements.S_mo_83482

/-!
# Failure of right-continuity under current-value conditioning (Proof)

We prove `OMA.S_mo_83482.main` by verifying that `0 != t` for every `0 < t` and taking
`t = delta / 2` to obtain `|z t true - z 0 true| = |1 - 1/2| = 1/2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  refine ⟨fun t ht => ?_, fun z hz0 hzt δ hδ => ?_⟩
  · simpa using ht.ne
  · refine ⟨δ / 2, half_pos hδ, half_lt_self hδ, ?_⟩
    rw [hzt (δ / 2) (half_pos hδ) true, hz0 true]
    norm_num
