import OMAStatements.S_oeis_a030052

open scoped BigOperators
open OMA.S_oeis_a030052

private theorem belowSumOne : firstBelowSum 1 = 3 := by
  apply IsLeast.csInf_eq
  refine ⟨by decide, ?_⟩
  intro m hm
  change 0 < m ∧ m ^ 1 ≤ ∑ k ∈ Finset.Ico 1 m, k ^ 1 at hm
  by_contra! h
  have cases : m = 1 ∨ m = 2 := by omega
  rcases cases with rfl | rfl
  · exact (by decide : ¬ ((1 : ℕ) ^ 1 ≤ ∑ k ∈ Finset.Ico 1 1, k ^ 1)) hm.2
  · exact (by decide : ¬ ((2 : ℕ) ^ 1 ≤ ∑ k ∈ Finset.Ico 1 2, k ^ 1)) hm.2

private theorem doublingOne : firstDoubling 1 = 2 := by
  apply IsLeast.csInf_eq
  refine ⟨by decide, ?_⟩
  intro m hm
  change 0 < m ∧ (m + 1) ^ 1 < 2 * m ^ 1 at hm
  simp only [pow_one] at hm
  exact show 2 ≤ m by omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a030052.main) := by
  intro h
  have e := (h 1 (by decide)).2
  rw [belowSumOne, doublingOne] at e
  omega
