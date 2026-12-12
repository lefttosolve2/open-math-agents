import OMAStatements.S_oeis_a289105

open OMA.S_oeis_a289105 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289105.main) := by
  intro h
  have e : Nat.nth (W · = 0) 1 = 1 := Nat.nth_count (p := (W · = 0)) (n := 1) (by decide)
  have t := (h.2 2 (by decide)).1
  norm_num [a,e] at t
