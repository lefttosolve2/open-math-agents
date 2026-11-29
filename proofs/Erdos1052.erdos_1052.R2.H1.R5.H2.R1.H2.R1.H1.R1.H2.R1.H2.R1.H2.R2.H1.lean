import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro p x a hp hp2 hd
  letI : Fact p.Prime := ⟨hp⟩
  dsimp only
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hx : (x : ZMod p) ^ a = -1 := by linear_combination hz
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have ht : (2 : ZMod p) = 0 := by linear_combination -h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using ht)))
  have hdiv : orderOf (x : ZMod p) ∣ 2 * a := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm, pow_mul, hx]
    norm_num
  have hnot : ¬ orderOf (x : ZMod p) ∣ a :=
    fun h => hne (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  refine ⟨hdiv, hnot, ?_⟩
  intro hlin
  by_contra! hsmall
  have ha : a ≠ 0 := fun h => hnot (h ▸ dvd_zero _)
  have hpos := Nat.pos_of_dvd_of_pos hdiv (by omega)
  have htwo : orderOf (x : ZMod p) = 2 := by
    by_contra h
    have hone : orderOf (x : ZMod p) = 1 := by omega
    exact hnot (hone ▸ one_dvd a)
  have hs : (x : ZMod p) ^ 2 = 1 := htwo ▸ pow_orderOf_eq_one (x : ZMod p)
  rcases sq_eq_one_iff.mp hs with h | h
  · exact hne (by simpa [h] using hx.symm)
  · apply hlin
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simp [h]
