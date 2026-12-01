import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R1

/-!
# Unfriendly partitions for graphs where every vertex has infinite degree

Applies `OMA.R_opg_unfriendly_partitions_R1_H2_R1.all_infinite_degree` (credited to `@jjbaloo2023`
in the parent reduction) to discharge `H2`.
-/

theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R1_H2_R1.H2 :=
  fun _ _ _ G hG => OMA.R_opg_unfriendly_partitions_R1_H2_R1.all_infinite_degree G hG
