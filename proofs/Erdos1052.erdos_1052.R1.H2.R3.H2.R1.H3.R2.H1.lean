import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R2.H1
-- Credit: @perturbedmuffin
-- In ZMod 3, a residue of 2 is -1, so 1 + p ^ e vanishes exactly when the exponent is odd.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, ho⟩
    rw [← ZMod.natCast_eq_zero_iff (1 + p ^ e) 3]
    have hcast : (p : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod p 3, hp]
      decide
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hcast, ho.neg_one_pow]
    decide
  · intro h
    rw [← ZMod.natCast_eq_zero_iff (1 + p ^ e) 3]
    rcases h with hp | ⟨hp, he⟩
    · have hcast : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod p 3, hp]
        exact Nat.cast_one
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hcast, one_pow]
      decide
    · have hcast : (p : ZMod 3) = -1 := by
        rw [← ZMod.natCast_mod p 3, hp]
        decide
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hcast, he.neg_one_pow]
      decide
