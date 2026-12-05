import OMAStatements.S_oeis_a228541

-- Problem: A228541: Numbers having at least one prime factor of the form 30*k + 1.
-- Original proof credit: @agchua
-- Idea: m = 6061 = 11 * 19 * 29 is a counterexample. None of its prime factors is 1 mod 30. With
-- z = exp(pi i / 15) we have (-1)^(k/15) = z^(k mod 30), and S(6061) is the sum of mu(d) z^d over the
-- eight divisors of 6061, which cancel in pairs mod 30. Shorter version: the divisors come from
-- Nat.divisors_mul, the Moebius values are checked by the kernel, and simp does the cancellation.

open OMA.S_oeis_a228541 ArithmeticFunction Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228541.main) := by
  intro H
  have divs : Nat.divisors 6061 = {1, 11, 19, 29, 209, 319, 551, 6061} := by
    rw [show 6061 = 11 * 19 * 29 by rfl, Nat.divisors_mul, Nat.divisors_mul, Nat.Prime.divisors (by norm_num),
      Nat.Prime.divisors (by norm_num), Nat.Prime.divisors (by norm_num)]; decide
  have z30 : exp (Real.pi * I / 15) ^ 30 = 1 := by
    rw [← exp_nat_mul, ← exp_two_pi_mul_I]; push_cast; ring_nf
  have e (k : ℕ) : (-1 : ℂ) ^ ((k : ℂ) / 15) = exp (Real.pi * I / 15) ^ (k % 30) := by
    rw [← pow_eq_pow_mod k z30, cpow_def_of_ne_zero (by norm_num), log_neg_one, ← exp_nat_mul]
    ring_nf
  have hz : MZero 6061 := by
    unfold MZero S
    simp only [ite_mul, one_mul, zero_mul, norm_eq_zero]
    rw [← Finset.sum_filter, show (Finset.Icc 1 6061).filter (· ∣ 6061) = Nat.divisors 6061 from rfl, divs]
    simp [Finset.sum_insert, e, show moebius 209 = 1 by decide +kernel, show moebius 319 = 1 by decide +kernel,
      show moebius 551 = 1 by decide +kernel, show moebius 6061 = -1 by decide +kernel,
      show moebius 11 = -1 by decide +kernel, show moebius 19 = -1 by decide +kernel,
      show moebius 29 = -1 by decide +kernel]
  obtain ⟨p, hp, hpd, h30⟩ := (H 6061 (by norm_num)).2 hz
  have := Nat.mem_divisors.2 ⟨hpd, by norm_num⟩
  simp [divs] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | norm_num at hp
