import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro P d m hbound hP
  apply le_trans (b := 1) _ (by decide)
  apply Finset.card_le_one_iff.mpr
  intro p q hp hq
  by_contra hne
  obtain ⟨hpp, hp3, hmp, hop⟩ := hP p hp
  obtain ⟨hqp, _, hmq, _⟩ := hP q hq
  letI : Fact p.Prime := ⟨hpp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hdvd := ZMod.orderOf_dvd_card_sub_one hn
  rw [hop] at hdvd
  have hd : d ≠ 0 := by
    intro hz
    simp [hz] at hdvd
    omega
  have hpow : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hd
  have divides (r : ℕ) (hr : r ∈ P) : r ∣ 2 ^ d - 1 := by
    apply (Nat.modEq_iff_dvd' hpow.le).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_one, Nat.cast_pow, ← (hP r hr).2.2.2]
    simpa using (pow_orderOf_eq_one (2 : ZMod r)).symm
  have hprod := ((Nat.coprime_primes hpp hqp).mpr hne).mul_dvd_of_dvd_of_dvd
    (divides p hp) (divides q hq)
  have hle := Nat.le_of_dvd (by omega : 0 < 2 ^ d - 1) hprod
  have hlo := Nat.mul_le_mul hmp hmq
  rw [pow_two] at hbound
  omega
