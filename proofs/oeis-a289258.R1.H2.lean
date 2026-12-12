import OMAReductions.R_oeis_a289258_R1

-- Leaf H2 of oeis-a289258.R1: 2 is a non-residue mod p for p = 3 mod 8 (Euler criterion).

theorem OMA.solution : OMA.R_oeis_a289258_R1.H2 := by
  intro p hp h8
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  rcases ZMod.pow_div_two_eq_neg_one_or_one p h2 with h | h
  · exact absurd ((ZMod.euler_criterion p h2).mpr h) hns
  · exact h
