import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1.H1 := by
  intro p e q hq hodd hd
  by_cases he : q ∣ e
  · exact Or.inl he
  right
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero q)
  have hqp : ¬ q ∣ p := by
    intro h
    have hsum := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
    have hpow := dvd_trans h (dvd_pow_self p he0)
    exact hq.not_dvd_one ((Nat.dvd_add_left hpow).mp hsum)
  have hcop := (hq.coprime_iff_not_dvd.mpr hqp).symm.pow_right 2
  let x : ZMod (q ^ 2) := p
  have hneg : x ^ e = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    change 1 + x ^ e = 0 at hz
    linear_combination hz
  have hdbl : orderOf x ∣ e * 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hneg]
    ring
  have hphi : orderOf x ∣ q * (q - 1) := by
    have h := (ZMod.natCast_eq_natCast_iff ..).2 (Nat.ModEq.pow_totient hcop)
    rw [Nat.totient_prime_pow_succ hq 1, pow_one] at h
    apply orderOf_dvd_of_pow_eq_one
    simpa [x] using h
  have hq2 : ¬ q ∣ 2 := fun h => hodd (le_antisymm (Nat.le_of_dvd (by decide) h) hq.two_le)
  have horder : Nat.Coprime (orderOf x) q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    exact (hq.dvd_mul.mp (dvd_trans h hdbl)).elim he hq2
  apply (ZMod.natCast_eq_natCast_iff ..).1
  push_cast
  exact orderOf_dvd_iff_pow_eq_one.mp (horder.dvd_of_dvd_mul_left hphi)
