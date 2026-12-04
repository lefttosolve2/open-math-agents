import OMAStatements.S_arxiv_2502_05152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_05152.main := by
  intro I J K _ stations chargers x binary assignment i j hj
  rw [← assignment i]
  exact Finset.single_le_sum (f := fun j => ∑ k ∈ chargers, x i j k)
    (fun _ _ => Nat.zero_le _) hj
