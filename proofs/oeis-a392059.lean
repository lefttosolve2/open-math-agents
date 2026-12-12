import OMAStatements.S_oeis_a392059
open OMA.S_oeis_a392059
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392059.main) := fun h => by
  have : a 1 = 1 := by norm_num [a, Nat.primesLE]
  obtain ⟨z, hz⟩ := (this ▸ (h 1 one_pos).1).2 0
  simp [falling, imaginaryUnit, Zsqrtd.ext_iff] at hz
  omega
