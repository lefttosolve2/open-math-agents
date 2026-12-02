import OMAStatements.S_mo_311345

open Polynomial
open OMA.S_mo_311345

theorem OMA.solution : type_of% @OMA.S_mo_311345.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P]
  · simp [P]
  · simp [P, Finset.sum_range_succ]
  · simp [P, Finset.sum_range_succ]
  · have h42 : Nat.choose 4 2 = 6 := by decide
    simp [P, Finset.sum_range_succ, h42]
  · have h52 : Nat.choose 5 2 = 10 := by decide
    simp [P, Finset.sum_range_succ, h52]
  · have h62 : Nat.choose 6 2 = 15 := by decide
    have h63 : Nat.choose 6 3 = 20 := by decide
    simp [P, Finset.sum_range_succ, h62, h63]
