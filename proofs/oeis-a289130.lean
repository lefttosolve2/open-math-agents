import OMAStatements.S_oeis_a289130

open OMA.S_oeis_a289130 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289130.main) := fun h => by
  have e : Nat.nth (W · = 1) 1 = 5 := Nat.nth_count (p := (W · = 1)) (n := 5) (by decide)
  absurd (h.2 2 (by decide)).1
  norm_num [a, e]
