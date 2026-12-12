import OMAStatements.S_oeis_a308471
open OMA.S_oeis_a308471
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308471.main) := fun h => by
  have h := ((h 2).2 (.inr ⟨2, by decide⟩)).2 1 (by decide) (by decide)
  norm_num [ratio, A057660, Finset.sum_Icc_succ_top] at h
