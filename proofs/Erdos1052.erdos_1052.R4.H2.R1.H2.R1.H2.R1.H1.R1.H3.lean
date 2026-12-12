import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @NathanNT
open Finset

-- Work over the integers before reducing modulo the prime. Cancelling
-- the denominator in the residue field could lose the case q = -1.
private lemma quotient_sum (q e : ℕ) (he : Odd e) :
    (↑((1 + q ^ e) / (1 + q)) : ℤ) = ∑ i ∈ range e, (-(q : ℤ)) ^ i := by
  have div : 1 + q ∣ 1 + q ^ e := by
    simpa using Odd.nat_add_dvd_pow_add_pow 1 q he
  apply mul_right_cancel₀ (show ((1 + q : ℕ) : ℤ) ≠ 0 by positivity)
  rw [← Nat.cast_mul, Nat.div_mul_cancel div]
  have sum := geom_sum_mul_neg (-(q : ℤ)) e
  rw [he.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at sum
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using sum.symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro q e r _ he odd hr divides
  let _ : Fact r.Prime := ⟨hr⟩
  have zero : ∑ i ∈ range e, (-(q : ZMod r)) ^ i = 0 := by
    have hc := congrArg (Int.castRingHom (ZMod r)) (quotient_sum q e odd)
    simp only [map_sum, map_pow, map_neg, map_natCast] at hc
    exact hc.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr divides)
  by_cases h : -(q : ZMod r) = 1
  · have hd : r ∣ e := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [h] using zero
    exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hd, by omega⟩, Or.inl rfl⟩
  · have full : (-(q : ZMod r)) ^ e = 1 := by
      have g := geom_sum_mul (-(q : ZMod r)) e
      rw [zero, zero_mul] at g
      exact sub_eq_zero.mp g.symm
    have nonzero : -(q : ZMod r) ≠ 0 := by
      intro heq
      rw [heq, zero_pow (by omega)] at full
      exact zero_ne_one full
    obtain ⟨l, hl, ld⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp h)
    exact ⟨l, Nat.mem_primeFactors.mpr ⟨hl, ld.trans (orderOf_dvd_of_pow_eq_one full), by omega⟩,
      Or.inr (ld.trans (ZMod.orderOf_dvd_card_sub_one nonzero))⟩
