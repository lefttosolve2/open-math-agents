import OMAStatements.S_arxiv_2502_05152

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_05152.main := by
  intro I J K _ stations chargers x _ h i j hj
  rw [← h i]
  exact Finset.single_le_sum (f := fun j => ∑ k ∈ chargers, x i j k)
    (fun _ _ => Nat.zero_le _) hj
