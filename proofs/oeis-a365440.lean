import OMAStatements.S_oeis_a365440

open OMA.S_oeis_a365440

lemma oma_len_three : rowLength 3 = 2 := by
  have h : Nat.sqrt 25 = 5 := Nat.sqrt_eq' 5
  change (Nat.sqrt 25 - 1) / 2 = 2
  rw [h]

lemma oma_len_two : rowLength 2 = 1 := by
  have h₁ : 4 ≤ Nat.sqrt 17 := Nat.le_sqrt.mpr (by decide)
  have h₂ : Nat.sqrt 17 < 5 := Nat.sqrt_lt.mpr (by decide)
  change (Nat.sqrt 17 - 1) / 2 = 1
  omega

lemma oma_outer_three : pathSteps 3 = [true, true, false, true, false, false] := by
  unfold pathSteps
  rw [oma_len_three]
  rfl

lemma oma_inner_three : innerSteps 3 = [false, true, true, false, false, true] := by
  unfold innerSteps
  change [false] ++ pathSteps 2 ++ [true] = _
  unfold pathSteps
  rw [oma_len_two]
  rfl

lemma oma_col_one_three : inColumn 1 3 := by
  refine ⟨by decide, 0, 3, 3, 6, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro t ht
    unfold diagonalWidth
    rw [oma_outer_three, oma_inner_three]
    interval_cases t <;> decide
  · unfold sideCount interiorTurns
    rw [oma_outer_three, oma_inner_three]
    decide
  · unfold sideCount interiorTurns
    rw [oma_outer_three, oma_inner_three]
    decide

lemma oma_row_one_three : ¬ rowPattern 1 3 := by
  rintro ⟨z, hz⟩
  have h := congrArg List.length hz
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at h
  have hl : (rowA364639 3).length = 2 := by simp [rowA364639, oma_len_three]
  rw [hl] at h
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365440.main) := by
  intro h
  classical
  apply oma_row_one_three
  apply (h.1 1 3 (by decide) (by decide)).mp
  exact ⟨Nat.count (inColumn 1) 3 + 1, by decide, by omega, oma_col_one_three, by omega⟩
