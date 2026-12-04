import OMAStatements.S_arxiv_2502_05152
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_05152.main := by
  intro I J K inst stations chargers x _binary assignment i j hj
  rw [← assignment i]
  exact Finset.single_le_sum (fun a _ => Nat.zero_le (∑ k ∈ chargers, x i a k)) hj
