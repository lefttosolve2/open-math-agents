import OMAStatements.S_oeis_a088734

open OMA.S_oeis_a088734

private theorem term23 : IsTerm 23 := by
  refine ⟨2, 3, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro q hq hprime hlt
  interval_cases q <;> (try norm_num at hprime) <;> (try norm_num at hlt)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088734.main) := by
  intro h
  have hnon : (23 : ℕ) ∉ ({2,3,5,7,11,13,17,19} : Finset ℕ) := by decide
  exact hnon (h 23 term23 (by decide))