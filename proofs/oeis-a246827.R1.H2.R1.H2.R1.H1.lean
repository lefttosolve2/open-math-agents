import OMAReductions.R_oeis_a246827_R1_H2_R1_H2_R1

-- Step oeis-a246827.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a246827.R1.H2.R1.H2.R1
-- Credit: @saques
-- Euclid's construction: if 2^{k+1}-1 is prime, then 2^k * (2^{k+1}-1) is perfect.

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a246827_R1_H2_R1_H2_R1.H1 := by
  intro k hp
  have hpos : 0 < 2 ^ k * mersenne (k + 1) :=
    Nat.mul_pos (pow_pos two_pos _) hp.pos
  refine (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mpr ?_
  rw [← sigma_one_apply]
  have hk : k + 1 ≠ 0 := fun h => hp.ne_zero (by rw [h, mersenne_zero])
  have hodd : Odd (mersenne (k + 1)) := mersenne_odd.mpr hk
  have hcop : (2 ^ k).Coprime (mersenne (k + 1)) := by
    refine (Nat.prime_two.coprime_iff_not_dvd.2 ?_).pow_left k
    intro hdvd
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow Nat.prime_two]
  have hgeom : ∑ i ∈ Finset.range (k + 1), 2 ^ i = mersenne (k + 1) := by
    rw [Nat.geomSum_eq (Nat.le_refl 2), Nat.sub_one, mersenne]
    exact Nat.div_one _
  rw [hgeom]
  have hσM : sigma 1 (mersenne (k + 1)) = mersenne (k + 1) + 1 := by
    rw [← pow_one (mersenne (k + 1)), sigma_one_apply_prime_pow hp]
    simp [pow_succ]
  rw [hσM]
  have hsucc : mersenne (k + 1) + 1 = 2 ^ (k + 1) := by
    unfold mersenne
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ two_pos)
  rw [hsucc, pow_succ]
  ring
