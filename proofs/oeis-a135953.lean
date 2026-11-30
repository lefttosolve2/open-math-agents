import OMAStatements.S_oeis_a135953

-- p = 2k+1 and fib p = fib (k+1)^2 + fib k^2 with coprime terms, so -1 is a square mod fib p and every divisor
-- of fib p is a sum of two squares; split fib p = q * r with 2 <= q < fib p (not prime, Omega = 2 gives fib p >= 2).
open Nat ZMod in
theorem OMA.solution : type_of% @OMA.S_oeis_a135953.main := by
  rintro m ⟨p, hp, rfl, hm, hΩ⟩
  rcases hp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
  · simp at hΩ
  have h q (hq : q ∣ _) := eq_sq_add_sq_of_isSquare_mod_neg_one (isSquare_neg_one_of_dvd hq
    (isSquare_neg_one_of_eq_sq_add_sq_of_coprime (fib_two_mul_add_one k) (fib_coprime_fib_succ k).symm))
  obtain ⟨q, ⟨r, hr⟩, h1, h2⟩ :=
    exists_dvd_of_not_prime2 (ArithmeticFunction.cardFactors_pos_iff_one_lt.1 (by omega)) hm
  obtain ⟨⟨a, b, rfl⟩, c, d, rfl⟩ : _ ∧ _ := ⟨h q ⟨r, hr⟩, h r (Dvd.intro_left _ hr.symm)⟩
  exact ⟨a, b, c, d, hr, h1, by nlinarith⟩
