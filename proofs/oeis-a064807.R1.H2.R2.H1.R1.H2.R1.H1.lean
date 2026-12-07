import OMAReductions.R_oeis_a064807_R1_H2_R2_H1_R1_H2_R1

namespace A064807LargestPrime

open ArithmeticFunction

theorem solution : OMA.R_oeis_a064807_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro m p ho hm hp hpm hmax
  have hσ := hpm.trans hm
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ho.pos.ne'] at hσ
  simp only [mul_one] at hσ
  obtain ⟨q,hq,hqσ⟩ := (hp.prime.dvd_finsetProd_iff _).mp hσ
  obtain ⟨hqP,hqm,_⟩ := Nat.mem_primeFactors.mp hq
  letI : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := q
  have hsum : (∑ i ∈ Finset.range (m.factorization q+1), x^i) = 0 := by
    change (∑ i ∈ Finset.range (m.factorization q+1), (q : ZMod p)^i) = 0
    have hcast : ((∑ i ∈ Finset.range (m.factorization q+1), q^i : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hqσ
    simpa only [Nat.cast_sum, Nat.cast_pow] using hcast
  have hpow : x^(m.factorization q+1) = 1 := by
    have h := geom_sum_mul x (m.factorization q+1)
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : m.factorization q+1 ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hqp : q < p := by
    apply lt_of_le_of_ne (hmax q hqP hqm)
    intro h
    exact hx0 (by simp [x,h])
  have hx1 : x ≠ 1 := by
    intro h
    have hc : q%p = 1%p :=
      (ZMod.natCast_eq_natCast_iff q 1 p).mp (by simpa [x] using h)
    rw [Nat.mod_eq_of_lt hqp, Nat.mod_eq_of_lt hp.one_lt] at hc
    exact hqP.ne_one hc
  have hxneg : x ≠ -1 := by
    intro hx
    have h : ((q+1 : ℕ) : ZMod p) = 0 := by
      push_cast
      change x+1 = 0
      simp [hx]
    have hqd := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hpO := Nat.odd_iff.mp (Odd.of_dvd_nat ho hpm)
    have hqO := Nat.odd_iff.mp (Odd.of_dvd_nat ho hqm)
    have hl := Nat.le_of_dvd (by omega : 0 < q+1) hqd
    omega
  have hrsub : orderOf x ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have hrfac : orderOf x ∣ m.factorization q+1 := orderOf_dvd_of_pow_eq_one hpow
  have h0 : orderOf x ≠ 0 := by
    intro he
    have he' : p-1 = 0 := by simpa [he] using hrsub
    have := hp.one_lt
    omega
  have h1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
  have h2 : orderOf x ≠ 2 := by
    intro h
    apply sq_ne_one_iff.mpr ⟨hx1,hxneg⟩
    simpa [h] using pow_orderOf_eq_one x
  have hr : 3 ≤ orderOf x := by omega
  have hrf := Nat.le_of_dvd (by omega : 0 < m.factorization q+1) hrfac
  exact ⟨q,orderOf x,hqP,hqm,hqp,by omega,hr,hrfac,hrsub⟩

end A064807LargestPrime

theorem OMA.solution : OMA.R_oeis_a064807_R1_H2_R2_H1_R1_H2_R1.H1 :=
  A064807LargestPrime.solution
