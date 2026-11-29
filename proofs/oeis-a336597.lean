import OMAStatements.S_oeis_a336597

open OMA.S_oeis_a336597

private theorem qualifies_nine : Qualifies 441 9 := by
  have hpos : positiveCount 441 9 = 9 := by decide
  have hneg : negativeCount 441 9 = 1 := by decide
  unfold Qualifies
  rw [hpos, hneg]
  decide

private theorem qualifies_fortyNine : Qualifies 441 49 := by
  have hpos : positiveCount 441 49 = 49 := by decide
  have hneg : negativeCount 441 49 = 1 := by decide
  unfold Qualifies
  rw [hpos, hneg]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336597.main) := by
  intro conjecture
  rcases conjecture 441 (by decide) with ⟨k, _, unique⟩ | none
  · have heq : (9 : ℕ) = 49 := (unique 9 qualifies_nine).trans (unique 49 qualifies_fortyNine).symm
    exact (by decide : (9 : ℕ) ≠ 49) heq
  · exact none ⟨9, qualifies_nine⟩
