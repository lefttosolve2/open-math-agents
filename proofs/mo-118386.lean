import OMAStatements.S_mo_118386
import Mathlib

/-!
Proof of mo-118386 by computation: `S(9,4,3,6) = -3889`, `S(19,14,4,26) = 3738971` and
`S(19,14,4,23) = 2561821`, and `3889`, `3738971`, `2561821` are prime (`norm_num`).
-/

open OMA.S_mo_118386

theorem OMA.solution : type_of% @OMA.S_mo_118386.main := by
  refine ⟨?_, by norm_num, ⟨3738971, by norm_num, ?_⟩, ⟨2561821, by norm_num, ?_⟩⟩
  · simp [S, Finset.sum_range_succ, Nat.choose]
  · simp [S, Finset.sum_range_succ, Nat.choose]
  · simp [S, Finset.sum_range_succ, Nat.choose]
