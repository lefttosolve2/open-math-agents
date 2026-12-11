import OMAStatements.S_oeis_a357127

open OMA.S_oeis_a357127 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357127.main) := fun h =>
  absurd (h.2 16 18 (by decide) (by decide) (by decide) (by unfold a A081257; decide +kernel)).2 (by norm_num)
