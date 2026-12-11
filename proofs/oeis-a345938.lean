import OMAStatements.S_oeis_a345938

open Nat OMA.S_oeis_a345938 in
theorem OMA.solution : type_of% @OMA.S_oeis_a345938.main := by
  have U n (h : Squarefree n) : uphi n = n.totient := by
    rw [totient_eq_prod_factorization h.ne_zero, Finsupp.prod, support_factorization, uphi]
    exact Finset.prod_congr rfl fun p hp => by
      simp [factorization_eq_one_of_squarefree h (prime_of_mem_primeFactors hp)
        (dvd_of_mem_primeFactors hp)]
  refine ⟨fun n hn hs => ?_, fun n hn hp hd => ?_⟩
  · rcases hn.eq_or_lt with rfl | hn
    · simp [a, A160595, uphi]
    have e : Rat.divInt n.totient (n - 1 : ℕ) = n.totient / (n - 1) := by
      rw [Rat.divInt_eq_div]; push_cast [cast_sub hn.le]; rfl
    rw [a, A160595, if_neg hn.ne', U n hs, ← e, Rat.num_divInt, Int.sign_eq_one_of_pos (by omega),
      one_mul, Int.gcd_natCast_natCast, Int.natCast_ediv]
  have hs : Squarefree n := squarefree_iff_prime_squarefree.2 fun p pp h => by
    have := totient_dvd_of_dvd h
    rw [← sq, totient_prime_pow pp two_pos] at this
    have h2 := dvd_sub ((dvd_mul_right p p).trans h)
      ((dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num)) _).trans (this.trans hd))
    exact pp.not_dvd_one (by simpa [show n - (n - 1) = 1 by omega] using h2)
  rw [a, U n hs, gcd_eq_right hd, Nat.div_self (totient_pos.2 (by omega))]
  exact ⟨rfl, fun h => hp (squarefree_and_prime_pow_iff_prime.1 ⟨hs, h⟩)⟩
