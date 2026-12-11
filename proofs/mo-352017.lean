import OMAStatements.S_mo_352017

def c (i j k : Fin 3) : ℕ :=
  match i.1 + j.1 with
  | 3 => if k = 2 then 0 else 1
  | 4 => if k = 0 then 0 else 1
  | d => if k.1 = d then 1 else 0
open OMA.S_mo_352017 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352017.main) := fun h =>
  absurd (h 2 c Neg.neg) (by unfold Neutral Assoc OMA.S_mo_352017.Invertible; decide)
