import OMAStatements.S_mse_4782732

-- The table gives the first prime for each odd input 7 + 2*i, in increasing order.
-- Subtracting 3 and the table entry gives the second prime.
private def firstSummand (i : Fin 47) : ℕ :=
  ([2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3,
    5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3,
    5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3,
    3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7] : List ℕ)[i.val]?.getD 0

private theorem verifySummands : ∀ i : Fin 47,
    (firstSummand i).Prime ∧ (4 + 2 * i.val - firstSummand i).Prime ∧
      firstSummand i ≤ 4 + 2 * i.val := by
  decide

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  intro n hlo hhi hn
  let i : Fin 47 := ⟨(n - 7) / 2, by omega⟩
  have hn' : n = 7 + 2 * i.val := by
    dsimp [i]
    omega
  obtain ⟨hp, hq, hle⟩ := verifySummands i
  exact ⟨firstSummand i, 4 + 2 * i.val - firstSummand i, hp, hq, by omega⟩
