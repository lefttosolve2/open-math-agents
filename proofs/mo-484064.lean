import OMAStatements.S_mo_484064

namespace OMA.P_mo_484064

theorem big (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) : p < q := by
  haveI := Fact.mk hq
  have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have h1 : (2 : ZMod q) ^ p = 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at h0
    exact h0
  have hord : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one h1) with h | h
    · exfalso
      rw [orderOf_eq_one_iff] at h
      have h3 : ((1 : ℕ) : ZMod q) = 0 := by
        have : (2 : ZMod q) - 1 = 0 := by rw [h]; ring
        rw [Nat.cast_one]
        calc (1 : ZMod q) = 2 - 1 := by ring
          _ = 0 := this
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact hq.one_lt.ne' (Nat.dvd_one.1 h3)
    · exact h
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at h1
    exact zero_ne_one h1
  have := ZMod.orderOf_dvd_card_sub_one h2
  rw [hord] at this
  have hq2 := hq.two_le
  have := Nat.le_of_dvd (by omega) this
  omega

end OMA.P_mo_484064

open OMA.P_mo_484064 in
theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hp2 := hp.two_le
  have hn : 2 ^ p - 1 ≠ 0 := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp2
    omega
  rw [ArithmeticFunction.cardFactors_apply]
  set L := (2 ^ p - 1).primeFactorsList with hL
  have hprod : L.prod = 2 ^ p - 1 := Nat.prod_primeFactorsList hn
  have hle : (p + 1) ^ L.length ≤ 2 ^ p - 1 := by
    rw [← hprod]
    apply List.pow_card_le_prod
    intro q hq
    exact big p q hp (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
  have hle2 : ((p : ℝ) + 1) ^ L.length ≤ (2 : ℝ) ^ p := by
    have : (p + 1) ^ L.length ≤ 2 ^ p := le_trans hle (Nat.sub_le _ _)
    exact_mod_cast this
  have hlog : (L.length : ℝ) * Real.log ((p : ℝ) + 1) ≤ (p : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) hle2
    rwa [Real.log_pow, Real.log_pow] at this
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [le_div_iff₀ hlp]
  have h3 : Real.log (p : ℝ) ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have h4 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h5 : (0 : ℝ) ≤ L.length := by positivity
  have h6 : (0 : ℝ) ≤ p := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h5, mul_le_mul_of_nonneg_left h4.le h6]
