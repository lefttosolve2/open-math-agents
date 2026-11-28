import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Sketch: IsCoprime x y gives Int.gcd x y = 1, and gcd 1 z = 1.

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H2 := by
  intro x y z hxy _ _
  have h : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp hxy
  rw [h]
  simp
