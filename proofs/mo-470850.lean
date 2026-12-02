import OMAStatements.S_mo_470850
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470850.main := by
  have hs : ∀ n, OMA.S_mo_470850.s n = ∑ p ∈ Finset.range (n + 2), (n + 1).factorial / (2 * p.factorial * (n + 1 - p).factorial) := fun n => rfl
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  simp only [OMA.S_mo_470850.A, hs, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num
