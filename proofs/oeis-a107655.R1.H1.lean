import OMAReductions.R_oeis_a107655_R1

namespace OMA.R_oeis_a107655_R1

theorem prime_of_lucas_two_three {p r s : ℕ} {a : ZMod p}
    (h : p - 1 = 2 ^ r * 3 ^ s) (ha : a ^ (p - 1) = 1)
    (h2 : a ^ ((p - 1) / 2) ≠ 1) (h3 : a ^ ((p - 1) / 3) ≠ 1) :
    p.Prime := by
  apply lucas_primality p a ha
  intro q hq hqd
  rw [h, hq.dvd_mul] at hqd
  rcases hqd with hq2 | hq3
  · have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2)
    simpa only [heq] using h2
  · have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hq3)
    simpa only [heq] using h3

theorem prime_139969 : Nat.Prime 139969 := by
  apply prime_of_lucas_two_three (r := 6) (s := 7) (a := 13)
  · norm_num
  all_goals reduce_mod_char <;> decide +kernel

theorem prime_123834728449 : Nat.Prime 123834728449 := by
  apply prime_of_lucas_two_three (r := 21) (s := 10) (a := 7)
  · norm_num
  all_goals reduce_mod_char <;> decide +kernel

theorem prime_17832200896513 : Nat.Prime 17832200896513 := by
  apply prime_of_lucas_two_three (r := 25) (s := 12) (a := 19)
  · norm_num
  all_goals reduce_mod_char <;> decide +kernel

theorem prime_3851755393646593 : Nat.Prime 3851755393646593 := by
  apply prime_of_lucas_two_three (r := 28) (s := 15) (a := 5)
  · norm_num
  all_goals reduce_mod_char <;> decide +kernel

theorem prime_divisor_count {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_insert_of_notMem, Finset.card_singleton]
  simpa using hp.ne_one.symm

theorem prime_pow_divisor_count {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

end OMA.R_oeis_a107655_R1

open OMA.R_oeis_a107655_R1 in
theorem OMA.solution : OMA.R_oeis_a107655_R1.H1 := by
  intro n hn hlt
  have p5 : Nat.Prime 5 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p37 : Nat.Prime 37 := by norm_num
  have p257 : Nat.Prime 257 := by norm_num
  have p65537 : Nat.Prime 65537 := by norm_num
  interval_cases n
  case' «1» => refine ⟨3, by norm_num, ?_, by norm_num⟩
  case' «2» => refine ⟨5, by norm_num, ?_, by norm_num⟩
  case' «3» => refine ⟨5 * 17, by norm_num, ?_, by norm_num⟩
  case' «4» => refine ⟨17, by norm_num, ?_, by norm_num⟩
  case' «5» => refine ⟨5 * 257, by norm_num, ?_, by norm_num⟩
  case' «6» => refine ⟨17 * 257, by norm_num, ?_, by norm_num⟩
  case' «7» => refine ⟨2 ^ 2 * 139969, by norm_num, ?_, by norm_num⟩
  case' «8» => refine ⟨257, by norm_num, ?_, by norm_num⟩
  case' «9» => refine ⟨5 * 65537, by norm_num, ?_, by norm_num⟩
  case' «10» => refine ⟨17 * 65537, by norm_num, ?_, by norm_num⟩
  case' «11» => refine ⟨2 * 3 ^ 2 * 123834728449, by norm_num, ?_, by norm_num⟩
  case' «12» => refine ⟨257 * 65537, by norm_num, ?_, by norm_num⟩
  case' «13» => refine ⟨2 * 3 ^ 2 * 17832200896513, by norm_num, ?_, by norm_num⟩
  case' «14» => refine ⟨2 ^ 2 * 37 * 17832200896513, by norm_num, ?_, by norm_num⟩
  case' «15» => refine ⟨2 ^ 2 * 3 * 3851755393646593, by norm_num, ?_, by norm_num⟩
  case' «16» => refine ⟨65537, by norm_num, ?_, by norm_num⟩
  all_goals
    simp (disch := norm_num) only [Nat.totient_mul, Nat.Coprime.card_divisors_mul,
      Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 2),
      Nat.totient_prime_pow Nat.prime_three (by decide : 0 < 2),
      prime_pow_divisor_count Nat.prime_two, prime_pow_divisor_count Nat.prime_three,
      Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three, Nat.totient_prime p5,
      Nat.totient_prime p17, Nat.totient_prime p37, Nat.totient_prime p257, Nat.totient_prime p65537,
      Nat.totient_prime prime_139969, Nat.totient_prime prime_123834728449,
      Nat.totient_prime prime_17832200896513, Nat.totient_prime prime_3851755393646593,
      prime_divisor_count Nat.prime_two, prime_divisor_count Nat.prime_three, prime_divisor_count p5,
      prime_divisor_count p17, prime_divisor_count p37, prime_divisor_count p257,
      prime_divisor_count p65537, prime_divisor_count prime_139969,
      prime_divisor_count prime_123834728449, prime_divisor_count prime_17832200896513,
      prime_divisor_count prime_3851755393646593]
    norm_num
