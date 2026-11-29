import OMAStatements.S_mo_168474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨fun j => if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then -1 else 0, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · intro i
    by_cases h0 : (i : ℕ) = 0 <;> by_cases h1 : (i : ℕ) = 1 <;> simp [h0, h1]
  · intro _
    simp [Fin.sum_univ_succ]
