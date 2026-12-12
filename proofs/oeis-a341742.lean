import OMAStatements.S_oeis_a341742
open OMA.S_oeis_a341742
theorem OMA.solution : type_of% @OMA.S_oeis_a341742.main := fun h1 _ => (h1 2 (by norm_num) 2 3 (by norm_num) (by
    norm_num [Function.iterate_succ, parent])).elim
