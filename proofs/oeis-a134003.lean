import OMAStatements.S_oeis_a134003

-- Each of the two factors below lies strictly between zero and the proposed prime.
private lemma small {n a b : ℤ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h : n * (n + 5) = a * (a + 5) + b * (b + 5)) :
    ¬ n ^ 2 + (n + 5) ^ 2 ∣ 2*n*a + 5*(n + a - b) := by
  have hbn : b < n := by
    by_contra! hle
    nlinarith
  have pos : 0 < 2*n*a + 5*(n + a - b) := by nlinarith
  intro hd
  -- The gap is exactly (n-a)² + (b+5)².
  nlinarith [Int.le_of_dvd pos hd, sq_nonneg (n-a)]

theorem OMA.solution : type_of% @OMA.S_oeis_a134003.main := by
  rintro n hn hp ⟨a, b, ha, hb, h⟩
  have hP : Prime ((n : ℤ)^2 + (n + 5)^2) := by
    exact_mod_cast (Nat.prime_iff_prime_int.mp hp)
  zify at hn ha hb h
  -- Multiply the two factors exchanged by swapping a and b.
  have hd : (n : ℤ)^2 + (n + 5)^2 ∣
      (2*(n : ℤ)*a + 5*((n : ℤ) + a - b)) * (2*(n : ℤ)*b + 5*((n : ℤ) + b - a)) := by
    refine ⟨(n : ℤ)^2 - ((a : ℤ) - b)^2, ?_⟩
    linear_combination -2 * (n : ℤ)^2 * h
  exact (hP.dvd_or_dvd hd).elim (small hn ha hb h) (small hn hb ha (h.trans (add_comm _ _)))
