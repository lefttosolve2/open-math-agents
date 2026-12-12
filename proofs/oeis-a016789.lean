import OMAStatements.S_oeis_a016789

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a016789.lean (via LTS Wiki)
open OMA.S_oeis_a016789
theorem OMA.solution : type_of% @OMA.S_oeis_a016789.main := by
  intro y
  have := (ZMod.intCast_eq_intCast_iff' (↑y^3) y 3).1 (by simp)
  unfold a
  constructor <;> rintro ⟨i,h⟩
  · exact ⟨↑y^3/3, by omega⟩
  · exact ⟨y/3, by omega⟩
