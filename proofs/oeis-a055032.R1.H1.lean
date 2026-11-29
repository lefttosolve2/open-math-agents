import OMAReductions.R_oeis_a055032_R1

-- Step oeis-a055032.R1.H1: Fermat's little theorem gives m^(p-1) = 1 in ZMod p
-- for 1 <= m <= p - 1, so the sum is p - 1 = -1.  After @jarrettbranch's
-- prime_dvd in reductions/oeis-a055030.R1.

theorem OMA.solution : OMA.R_oeis_a055032_R1.H1 := by
  intro p hp
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod p))]
  · simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have h1 : 1 ≤ p := hp.one_le
    rw [show p - 1 + 1 - 1 = p - 1 by omega]
    rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel h1, ZMod.natCast_self]
  · intro m hm
    rw [Finset.mem_Icc] at hm
    apply ZMod.pow_card_sub_one_eq_one
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
