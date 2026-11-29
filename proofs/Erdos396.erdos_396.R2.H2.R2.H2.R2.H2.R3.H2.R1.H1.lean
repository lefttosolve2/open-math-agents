import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R1.H1 := by
  intro p q hp
  letI : Fact p.Prime := ⟨hp⟩
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hd
    by_cases carry : p ≤ 2 * (q % p)
    · exact ⟨0, by simpa using carry⟩
    have small := lt_of_not_ge carry
    have pos : 0 < q := by
      by_contra! hz
      have : q = 0 := by omega
      subst q
      exact hp.not_dvd_one (by simpa using hd)
    have split : 2 * q = 2 * (q % p) + p * (2 * (q / p)) := by
      have := Nat.mod_add_div q p
      nlinarith
    have hm : (2 * q) % p = 2 * (q % p) := by
      rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
    have hdiv : (2 * q) / p = 2 * (q / p) := by
      rw [split, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt small, Nat.zero_add]
    have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 * q) (k := q) (p := p)
    rw [hm, hdiv] at lucas
    have prod := Nat.modEq_zero_iff_dvd.mp
      (lucas.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    rcases hp.dvd_mul.mp prod with digit | rest
    · have bound : p ≤ 2 * (q % p) := hp.dvd_factorial.mp (by
        rw [← Nat.choose_mul_factorial_mul_factorial (show q % p ≤ 2 * (q % p) by omega)]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left digit _) _)
      exact (carry bound).elim
    · obtain ⟨r, hr⟩ := ih (q / p) (Nat.div_lt_self pos hp.one_lt) rest
      exact ⟨r + 1, by simpa [Nat.div_div_eq_div_mul, pow_succ'] using hr⟩
