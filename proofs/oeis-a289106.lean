import OMAStatements.S_oeis_a289106

open OMA.S_oeis_a289106 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289106.main) := fun h => by
  have e : Nat.nth (W · = 1) 3 = 16 := Nat.nth_count (p := (W · = 1)) (n := 16) (by decide +kernel)
  absurd (h.2 4 le_rfl).2
  norm_num [a, e]
