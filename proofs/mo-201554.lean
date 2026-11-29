import OMAStatements.S_mo_201554

open Polynomial OMA.S_mo_201554

theorem OMA.solution : type_of% @OMA.S_mo_201554.main := by
  intro n hn
  have h_cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by
    have : n ∈ ({2, 3, 4, 5, 6} : Finset ℕ) := by
      rwa [show Finset.Icc 2 6 = {2, 3, 4, 5, 6} by decide] at hn
    simpa using this
  rcases h_cases with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [D, R, Z, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.descFactorial, Nat.factorial, Nat.choose]
    ring
