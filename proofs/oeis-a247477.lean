import OMAStatements.S_oeis_a247477

open OMA.S_oeis_a247477 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247477.main) := fun h => by
  have : b 12 = 312 := by simpa using congrArg (·.getD 12 0) h
  have : b 12 ≤ 300 := Nat.sInf_le ⟨by norm_num, by decide⟩
  omega
