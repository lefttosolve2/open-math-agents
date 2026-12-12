import OMAStatements.S_oeis_a288931

open OMA.S_oeis_a288931 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288931.main) := by
  intro h
  have e : Nat.nth (W · = 1) 1 = 3 := Nat.nth_count (p := (W · = 1)) (n := 3) (by decide)
  have t := (h.2 2 (by decide)).1
  norm_num [a,e] at t
