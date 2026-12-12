import OMAReductions.R_oeis_a319045_R1

namespace OMA.P_oeis_a319045_R1_H2

private lemma card_divisors_eq_six_of_pow_five {n p : ℕ} (h : n = p ^ 5) (hp : p.Prime) :
    n.divisors.card = 6 := by
  rw [h, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_divisors_eq_six_of_sq_mul {n p q : ℕ} (h : n = p ^ 2 * q)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    n.divisors.card = 6 := by
  have hcop : (p ^ 2).Coprime q := (hp.coprime_iff_not_dvd.mpr
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))).pow_left 2
  rw [h, hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range,
    hq.divisors, Finset.card_pair hq.ne_one.symm]

private theorem h2_proof : OMA.R_oeis_a319045_R1.H2 := by
  dsimp only [OMA.R_oeis_a319045_R1.H2]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro p hp hle
    interval_cases p <;> norm_num at hp <;> norm_num
  · intro i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · fin_cases i
      · exact card_divisors_eq_six_of_pow_five (p := 83) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_pow_five (p := 89) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 19) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 37) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 31) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 23) (q := 101) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 103) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 107) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 17) (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 7) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 29) (q := 113) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_pow_five (p := 127) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_pow_five (p := 131) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_pow_five (p := 137) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 11) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 13) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 139) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 149) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 151) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_pow_five (p := 157) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_pow_five (p := 3) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 163) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 167) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 173) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 179) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 181) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 5) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 191) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 193) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_pow_five (p := 197) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 199) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 211) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_pow_five (p := 223) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 227) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact card_divisors_eq_six_of_sq_mul (p := 229) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OMA.P_oeis_a319045_R1_H2

theorem OMA.solution : OMA.R_oeis_a319045_R1.H2 :=
  OMA.P_oeis_a319045_R1_H2.h2_proof
