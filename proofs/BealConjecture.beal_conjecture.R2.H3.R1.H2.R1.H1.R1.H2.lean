import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1

/-! # Beal Conjecture (3,3,5) cube-gap step -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro u v hv h
  have hp : 0 < v := Nat.pos_of_ne_zero hv
  by_cases hu : u ≤ v
  · have := Nat.pow_le_pow_left hu 3; omega
  · have := Nat.pow_le_pow_left (not_le.mp hu) 3; nlinarith

