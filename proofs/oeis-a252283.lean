import OMAStatements.S_oeis_a252283

open OMA.S_oeis_a252283

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252283.main) := by
  intro h
  obtain ⟨k, _, _, first, value⟩ := (h 5 (by decide)).2 (Or.inr rfl) 43 (by decide) (by decide)
  have bound : k ≤ 57 := le_of_not_gt fun hk => first 57 (by decide) hk (by decide +kernel)
  exact (by decide +kernel : ∀ j ≤ 57, s 5 j ≠ 43) k bound value
