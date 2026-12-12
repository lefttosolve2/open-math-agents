import OMAStatements.S_oeis_a289036

open OMA.S_oeis_a289036 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289036.main) := fun h => by
  have e : Nat.nth (W · = 0) 1 = 1 := Nat.nth_count (p := (W · = 0)) (n := 1) (by decide)
  absurd (h.2 2 (by decide)).2
  norm_num [a, e]
