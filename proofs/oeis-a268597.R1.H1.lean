import OMAReductions.R_oeis_a268597_R1

theorem OMA.solution : OMA.R_oeis_a268597_R1.H1 := by
  intro n hn
  interval_cases n
  · refine ⟨1, by norm_num, ?_⟩
    have hφ : Nat.totient 1 = 1 := by
      decide
    rw [hφ]
    all_goals norm_num
  · refine ⟨4, by norm_num, ?_⟩
    have hφ : Nat.totient 4 = 2 := by
      rw [show 4 = 2 ^ 2 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨9, by norm_num, ?_⟩
    have hφ : Nat.totient 9 = 6 := by
      rw [show 9 = 3 ^ 2 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨8, by norm_num, ?_⟩
    have hφ : Nat.totient 8 = 4 := by
      rw [show 8 = 2 ^ 3 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨25, by norm_num, ?_⟩
    have hφ : Nat.totient 25 = 20 := by
      rw [show 25 = 5 ^ 2 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨18, by norm_num, ?_⟩
    have hφ : Nat.totient 18 = 6 := by
      rw [show 18 = 2 ^ 1 * 9 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 9)]
      have hB : Nat.totient 9 = 6 := by
        rw [show 9 = 3 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨15, by norm_num, ?_⟩
    have hφ : Nat.totient 15 = 8 := by
      rw [show 15 = 3 ^ 1 * 5 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 5)]
      have hB : Nat.totient 5 = 4 := by
        rw [show 5 = 5 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨16, by norm_num, ?_⟩
    have hφ : Nat.totient 16 = 8 := by
      rw [show 16 = 2 ^ 4 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨21, by norm_num, ?_⟩
    have hφ : Nat.totient 21 = 12 := by
      rw [show 21 = 3 ^ 1 * 7 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 7)]
      have hB : Nat.totient 7 = 6 := by
        rw [show 7 = 7 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨50, by norm_num, ?_⟩
    have hφ : Nat.totient 50 = 20 := by
      rw [show 50 = 2 ^ 1 * 25 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 25)]
      have hB : Nat.totient 25 = 20 := by
        rw [show 25 = 5 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨35, by norm_num, ?_⟩
    have hφ : Nat.totient 35 = 24 := by
      rw [show 35 = 5 ^ 1 * 7 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 7)]
      have hB : Nat.totient 7 = 6 := by
        rw [show 7 = 7 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨36, by norm_num, ?_⟩
    have hφ : Nat.totient 36 = 12 := by
      rw [show 36 = 2 ^ 2 * 9 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 9)]
      have hB : Nat.totient 9 = 6 := by
        rw [show 9 = 3 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨33, by norm_num, ?_⟩
    have hφ : Nat.totient 33 = 20 := by
      rw [show 33 = 3 ^ 1 * 11 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 11)]
      have hB : Nat.totient 11 = 10 := by
        rw [show 11 = 11 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨98, by norm_num, ?_⟩
    have hφ : Nat.totient 98 = 42 := by
      rw [show 98 = 2 ^ 1 * 49 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 49)]
      have hB : Nat.totient 49 = 42 := by
        rw [show 49 = 7 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨39, by norm_num, ?_⟩
    have hφ : Nat.totient 39 = 24 := by
      rw [show 39 = 3 ^ 1 * 13 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 13)]
      have hB : Nat.totient 13 = 12 := by
        rw [show 13 = 13 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨32, by norm_num, ?_⟩
    have hφ : Nat.totient 32 = 16 := by
      rw [show 32 = 2 ^ 5 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨65, by norm_num, ?_⟩
    have hφ : Nat.totient 65 = 48 := by
      rw [show 65 = 5 ^ 1 * 13 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 13)]
      have hB : Nat.totient 13 = 12 := by
        rw [show 13 = 13 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨54, by norm_num, ?_⟩
    have hφ : Nat.totient 54 = 18 := by
      rw [show 54 = 2 ^ 1 * 27 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 27)]
      have hB : Nat.totient 27 = 18 := by
        rw [show 27 = 3 ^ 3 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨51, by norm_num, ?_⟩
    have hφ : Nat.totient 51 = 32 := by
      rw [show 51 = 3 ^ 1 * 17 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 17)]
      have hB : Nat.totient 17 = 16 := by
        rw [show 17 = 17 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨100, by norm_num, ?_⟩
    have hφ : Nat.totient 100 = 40 := by
      rw [show 100 = 2 ^ 2 * 25 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 25)]
      have hB : Nat.totient 25 = 20 := by
        rw [show 25 = 5 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨45, by norm_num, ?_⟩
    have hφ : Nat.totient 45 = 24 := by
      rw [show 45 = 3 ^ 2 * 5 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 5)]
      have hB : Nat.totient 5 = 4 := by
        rw [show 5 = 5 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨70, by norm_num, ?_⟩
    have hφ : Nat.totient 70 = 24 := by
      rw [show 70 = 2 ^ 1 * 35 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 35)]
      have hB : Nat.totient 35 = 24 := by
        rw [show 35 = 5 ^ 1 * 7 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 7)]
        have hB : Nat.totient 7 = 6 := by
          rw [show 7 = 7 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨95, by norm_num, ?_⟩
    have hφ : Nat.totient 95 = 72 := by
      rw [show 95 = 5 ^ 1 * 19 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 19)]
      have hB : Nat.totient 19 = 18 := by
        rw [show 19 = 19 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨72, by norm_num, ?_⟩
    have hφ : Nat.totient 72 = 24 := by
      rw [show 72 = 2 ^ 3 * 9 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 9)]
      have hB : Nat.totient 9 = 6 := by
        rw [show 9 = 3 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨69, by norm_num, ?_⟩
    have hφ : Nat.totient 69 = 44 := by
      rw [show 69 = 3 ^ 1 * 23 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 23)]
      have hB : Nat.totient 23 = 22 := by
        rw [show 23 = 23 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨338, by norm_num, ?_⟩
    have hφ : Nat.totient 338 = 156 := by
      rw [show 338 = 2 ^ 1 * 169 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 169)]
      have hB : Nat.totient 169 = 156 := by
        rw [show 169 = 13 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨63, by norm_num, ?_⟩
    have hφ : Nat.totient 63 = 36 := by
      rw [show 63 = 3 ^ 2 * 7 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 7)]
      have hB : Nat.totient 7 = 6 := by
        rw [show 7 = 7 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨196, by norm_num, ?_⟩
    have hφ : Nat.totient 196 = 84 := by
      rw [show 196 = 2 ^ 2 * 49 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 49)]
      have hB : Nat.totient 49 = 42 := by
        rw [show 49 = 7 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨161, by norm_num, ?_⟩
    have hφ : Nat.totient 161 = 132 := by
      rw [show 161 = 7 ^ 1 * 23 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 23)]
      have hB : Nat.totient 23 = 22 := by
        rw [show 23 = 23 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨110, by norm_num, ?_⟩
    have hφ : Nat.totient 110 = 40 := by
      rw [show 110 = 2 ^ 1 * 55 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 55)]
      have hB : Nat.totient 55 = 40 := by
        rw [show 55 = 5 ^ 1 * 11 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 11)]
        have hB : Nat.totient 11 = 10 := by
          rw [show 11 = 11 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨87, by norm_num, ?_⟩
    have hφ : Nat.totient 87 = 56 := by
      rw [show 87 = 3 ^ 1 * 29 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 29)]
      have hB : Nat.totient 29 = 28 := by
        rw [show 29 = 29 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨64, by norm_num, ?_⟩
    have hφ : Nat.totient 64 = 32 := by
      rw [show 64 = 2 ^ 6 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨93, by norm_num, ?_⟩
    have hφ : Nat.totient 93 = 60 := by
      rw [show 93 = 3 ^ 1 * 31 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 31)]
      have hB : Nat.totient 31 = 30 := by
        rw [show 31 = 31 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨130, by norm_num, ?_⟩
    have hφ : Nat.totient 130 = 48 := by
      rw [show 130 = 2 ^ 1 * 65 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 65)]
      have hB : Nat.totient 65 = 48 := by
        rw [show 65 = 5 ^ 1 * 13 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 13)]
        have hB : Nat.totient 13 = 12 := by
          rw [show 13 = 13 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨75, by norm_num, ?_⟩
    have hφ : Nat.totient 75 = 40 := by
      rw [show 75 = 3 ^ 1 * 25 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 25)]
      have hB : Nat.totient 25 = 20 := by
        rw [show 25 = 5 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨108, by norm_num, ?_⟩
    have hφ : Nat.totient 108 = 36 := by
      rw [show 108 = 2 ^ 2 * 27 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 27)]
      have hB : Nat.totient 27 = 18 := by
        rw [show 27 = 3 ^ 3 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨217, by norm_num, ?_⟩
    have hφ : Nat.totient 217 = 180 := by
      rw [show 217 = 7 ^ 1 * 31 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 31)]
      have hB : Nat.totient 31 = 30 := by
        rw [show 31 = 31 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨182, by norm_num, ?_⟩
    have hφ : Nat.totient 182 = 72 := by
      rw [show 182 = 2 ^ 1 * 91 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 91)]
      have hB : Nat.totient 91 = 72 := by
        rw [show 91 = 7 ^ 1 * 13 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 13)]
        have hB : Nat.totient 13 = 12 := by
          rw [show 13 = 13 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨99, by norm_num, ?_⟩
    have hφ : Nat.totient 99 = 60 := by
      rw [show 99 = 3 ^ 2 * 11 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 11)]
      have hB : Nat.totient 11 = 10 := by
        rw [show 11 = 11 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨200, by norm_num, ?_⟩
    have hφ : Nat.totient 200 = 80 := by
      rw [show 200 = 2 ^ 3 * 25 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 25)]
      have hB : Nat.totient 25 = 20 := by
        rw [show 25 = 5 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨185, by norm_num, ?_⟩
    have hφ : Nat.totient 185 = 144 := by
      rw [show 185 = 5 ^ 1 * 37 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 37)]
      have hB : Nat.totient 37 = 36 := by
        rw [show 37 = 37 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨170, by norm_num, ?_⟩
    have hφ : Nat.totient 170 = 64 := by
      rw [show 170 = 2 ^ 1 * 85 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 85)]
      have hB : Nat.totient 85 = 64 := by
        rw [show 85 = 5 ^ 1 * 17 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 17)]
        have hB : Nat.totient 17 = 16 := by
          rw [show 17 = 17 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨123, by norm_num, ?_⟩
    have hφ : Nat.totient 123 = 80 := by
      rw [show 123 = 3 ^ 1 * 41 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 41)]
      have hB : Nat.totient 41 = 40 := by
        rw [show 41 = 41 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨140, by norm_num, ?_⟩
    have hφ : Nat.totient 140 = 48 := by
      rw [show 140 = 2 ^ 2 * 35 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 35)]
      have hB : Nat.totient 35 = 24 := by
        rw [show 35 = 5 ^ 1 * 7 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 7)]
        have hB : Nat.totient 7 = 6 := by
          rw [show 7 = 7 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨117, by norm_num, ?_⟩
    have hφ : Nat.totient 117 = 72 := by
      rw [show 117 = 3 ^ 2 * 13 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 13)]
      have hB : Nat.totient 13 = 12 := by
        rw [show 13 = 13 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨190, by norm_num, ?_⟩
    have hφ : Nat.totient 190 = 72 := by
      rw [show 190 = 2 ^ 1 * 95 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 95)]
      have hB : Nat.totient 95 = 72 := by
        rw [show 95 = 5 ^ 1 * 19 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 19)]
        have hB : Nat.totient 19 = 18 := by
          rw [show 19 = 19 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨215, by norm_num, ?_⟩
    have hφ : Nat.totient 215 = 168 := by
      rw [show 215 = 5 ^ 1 * 43 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 43)]
      have hB : Nat.totient 43 = 42 := by
        rw [show 43 = 43 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨144, by norm_num, ?_⟩
    have hφ : Nat.totient 144 = 48 := by
      rw [show 144 = 2 ^ 4 * 9 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 4) 9)]
      have hB : Nat.totient 9 = 6 := by
        rw [show 9 = 3 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨141, by norm_num, ?_⟩
    have hφ : Nat.totient 141 = 92 := by
      rw [show 141 = 3 ^ 1 * 47 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 47)]
      have hB : Nat.totient 47 = 46 := by
        rw [show 47 = 47 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨250, by norm_num, ?_⟩
    have hφ : Nat.totient 250 = 100 := by
      rw [show 250 = 2 ^ 1 * 125 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 125)]
      have hB : Nat.totient 125 = 100 := by
        rw [show 125 = 5 ^ 3 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨235, by norm_num, ?_⟩
    have hφ : Nat.totient 235 = 184 := by
      rw [show 235 = 5 ^ 1 * 47 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 47)]
      have hB : Nat.totient 47 = 46 := by
        rw [show 47 = 47 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨676, by norm_num, ?_⟩
    have hφ : Nat.totient 676 = 312 := by
      rw [show 676 = 2 ^ 2 * 169 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 169)]
      have hB : Nat.totient 169 = 156 := by
        rw [show 169 = 13 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨329, by norm_num, ?_⟩
    have hφ : Nat.totient 329 = 276 := by
      rw [show 329 = 7 ^ 1 * 47 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 47)]
      have hB : Nat.totient 47 = 46 := by
        rw [show 47 = 47 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨162, by norm_num, ?_⟩
    have hφ : Nat.totient 162 = 54 := by
      rw [show 162 = 2 ^ 1 * 81 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 81)]
      have hB : Nat.totient 81 = 54 := by
        rw [show 81 = 3 ^ 4 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨159, by norm_num, ?_⟩
    have hφ : Nat.totient 159 = 104 := by
      rw [show 159 = 3 ^ 1 * 53 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 53)]
      have hB : Nat.totient 53 = 52 := by
        rw [show 53 = 53 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨392, by norm_num, ?_⟩
    have hφ : Nat.totient 392 = 168 := by
      rw [show 392 = 2 ^ 3 * 49 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 49)]
      have hB : Nat.totient 49 = 42 := by
        rw [show 49 = 7 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨153, by norm_num, ?_⟩
    have hφ : Nat.totient 153 = 96 := by
      rw [show 153 = 3 ^ 2 * 17 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 17)]
      have hB : Nat.totient 17 = 16 := by
        rw [show 17 = 17 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨322, by norm_num, ?_⟩
    have hφ : Nat.totient 322 = 132 := by
      rw [show 322 = 2 ^ 1 * 161 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 161)]
      have hB : Nat.totient 161 = 132 := by
        rw [show 161 = 7 ^ 1 * 23 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 23)]
        have hB : Nat.totient 23 = 22 := by
          rw [show 23 = 23 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨371, by norm_num, ?_⟩
    have hφ : Nat.totient 371 = 312 := by
      rw [show 371 = 7 ^ 1 * 53 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 53)]
      have hB : Nat.totient 53 = 52 := by
        rw [show 53 = 53 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨220, by norm_num, ?_⟩
    have hφ : Nat.totient 220 = 80 := by
      rw [show 220 = 2 ^ 2 * 55 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 55)]
      have hB : Nat.totient 55 = 40 := by
        rw [show 55 = 5 ^ 1 * 11 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 11)]
        have hB : Nat.totient 11 = 10 := by
          rw [show 11 = 11 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨177, by norm_num, ?_⟩
    have hφ : Nat.totient 177 = 116 := by
      rw [show 177 = 3 ^ 1 * 59 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 59)]
      have hB : Nat.totient 59 = 58 := by
        rw [show 59 = 59 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨494, by norm_num, ?_⟩
    have hφ : Nat.totient 494 = 216 := by
      rw [show 494 = 2 ^ 1 * 247 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 247)]
      have hB : Nat.totient 247 = 216 := by
        rw [show 247 = 13 ^ 1 * 19 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (13 ^ 1) 19)]
        have hB : Nat.totient 19 = 18 := by
          rw [show 19 = 19 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨135, by norm_num, ?_⟩
    have hφ : Nat.totient 135 = 72 := by
      rw [show 135 = 3 ^ 3 * 5 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 3) 5)]
      have hB : Nat.totient 5 = 4 := by
        rw [show 5 = 5 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨128, by norm_num, ?_⟩
    have hφ : Nat.totient 128 = 64 := by
      rw [show 128 = 2 ^ 7 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨305, by norm_num, ?_⟩
    have hφ : Nat.totient 305 = 240 := by
      rw [show 305 = 5 ^ 1 * 61 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 61)]
      have hB : Nat.totient 61 = 60 := by
        rw [show 61 = 61 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨290, by norm_num, ?_⟩
    have hφ : Nat.totient 290 = 112 := by
      rw [show 290 = 2 ^ 1 * 145 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 145)]
      have hB : Nat.totient 145 = 112 := by
        rw [show 145 = 5 ^ 1 * 29 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 29)]
        have hB : Nat.totient 29 = 28 := by
          rw [show 29 = 29 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨427, by norm_num, ?_⟩
    have hφ : Nat.totient 427 = 360 := by
      rw [show 427 = 7 ^ 1 * 61 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 61)]
      have hB : Nat.totient 61 = 60 := by
        rw [show 61 = 61 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨260, by norm_num, ?_⟩
    have hφ : Nat.totient 260 = 96 := by
      rw [show 260 = 2 ^ 2 * 65 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 65)]
      have hB : Nat.totient 65 = 48 := by
        rw [show 65 = 5 ^ 1 * 13 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 13)]
        have hB : Nat.totient 13 = 12 := by
          rw [show 13 = 13 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨201, by norm_num, ?_⟩
    have hφ : Nat.totient 201 = 132 := by
      rw [show 201 = 3 ^ 1 * 67 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 67)]
      have hB : Nat.totient 67 = 66 := by
        rw [show 67 = 67 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨310, by norm_num, ?_⟩
    have hφ : Nat.totient 310 = 120 := by
      rw [show 310 = 2 ^ 1 * 155 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 155)]
      have hB : Nat.totient 155 = 120 := by
        rw [show 155 = 5 ^ 1 * 31 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 31)]
        have hB : Nat.totient 31 = 30 := by
          rw [show 31 = 31 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨335, by norm_num, ?_⟩
    have hφ : Nat.totient 335 = 264 := by
      rw [show 335 = 5 ^ 1 * 67 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 67)]
      have hB : Nat.totient 67 = 66 := by
        rw [show 67 = 67 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨216, by norm_num, ?_⟩
    have hφ : Nat.totient 216 = 72 := by
      rw [show 216 = 2 ^ 3 * 27 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 27)]
      have hB : Nat.totient 27 = 18 := by
        rw [show 27 = 3 ^ 3 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨213, by norm_num, ?_⟩
    have hφ : Nat.totient 213 = 140 := by
      rw [show 213 = 3 ^ 1 * 71 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 71)]
      have hB : Nat.totient 71 = 70 := by
        rw [show 71 = 71 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨434, by norm_num, ?_⟩
    have hφ : Nat.totient 434 = 180 := by
      rw [show 434 = 2 ^ 1 * 217 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 217)]
      have hB : Nat.totient 217 = 180 := by
        rw [show 217 = 7 ^ 1 * 31 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 31)]
        have hB : Nat.totient 31 = 30 := by
          rw [show 31 = 31 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨207, by norm_num, ?_⟩
    have hφ : Nat.totient 207 = 132 := by
      rw [show 207 = 3 ^ 2 * 23 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 23)]
      have hB : Nat.totient 23 = 22 := by
        rw [show 23 = 23 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨364, by norm_num, ?_⟩
    have hφ : Nat.totient 364 = 144 := by
      rw [show 364 = 2 ^ 2 * 91 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 91)]
      have hB : Nat.totient 91 = 72 := by
        rw [show 91 = 7 ^ 1 * 13 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 13)]
        have hB : Nat.totient 13 = 12 := by
          rw [show 13 = 13 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨245, by norm_num, ?_⟩
    have hφ : Nat.totient 245 = 168 := by
      rw [show 245 = 5 ^ 1 * 49 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 49)]
      have hB : Nat.totient 49 = 42 := by
        rw [show 49 = 7 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨638, by norm_num, ?_⟩
    have hφ : Nat.totient 638 = 280 := by
      rw [show 638 = 2 ^ 1 * 319 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 319)]
      have hB : Nat.totient 319 = 280 := by
        rw [show 319 = 11 ^ 1 * 29 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (11 ^ 1) 29)]
        have hB : Nat.totient 29 = 28 := by
          rw [show 29 = 29 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨511, by norm_num, ?_⟩
    have hφ : Nat.totient 511 = 432 := by
      rw [show 511 = 7 ^ 1 * 73 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 73)]
      have hB : Nat.totient 73 = 72 := by
        rw [show 73 = 73 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨400, by norm_num, ?_⟩
    have hφ : Nat.totient 400 = 160 := by
      rw [show 400 = 2 ^ 4 * 25 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 4) 25)]
      have hB : Nat.totient 25 = 20 := by
        rw [show 25 = 5 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨189, by norm_num, ?_⟩
    have hφ : Nat.totient 189 = 108 := by
      rw [show 189 = 3 ^ 3 * 7 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 3) 7)]
      have hB : Nat.totient 7 = 6 := by
        rw [show 7 = 7 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨370, by norm_num, ?_⟩
    have hφ : Nat.totient 370 = 144 := by
      rw [show 370 = 2 ^ 1 * 185 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 185)]
      have hB : Nat.totient 185 = 144 := by
        rw [show 185 = 5 ^ 1 * 37 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 37)]
        have hB : Nat.totient 37 = 36 := by
          rw [show 37 = 37 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨395, by norm_num, ?_⟩
    have hφ : Nat.totient 395 = 312 := by
      rw [show 395 = 5 ^ 1 * 79 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 79)]
      have hB : Nat.totient 79 = 78 := by
        rw [show 79 = 79 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨340, by norm_num, ?_⟩
    have hφ : Nat.totient 340 = 128 := by
      rw [show 340 = 2 ^ 2 * 85 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 85)]
      have hB : Nat.totient 85 = 64 := by
        rw [show 85 = 5 ^ 1 * 17 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 17)]
        have hB : Nat.totient 17 = 16 := by
          rw [show 17 = 17 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨249, by norm_num, ?_⟩
    have hφ : Nat.totient 249 = 164 := by
      rw [show 249 = 3 ^ 1 * 83 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 83)]
      have hB : Nat.totient 83 = 82 := by
        rw [show 83 = 83 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨518, by norm_num, ?_⟩
    have hφ : Nat.totient 518 = 216 := by
      rw [show 518 = 2 ^ 1 * 259 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 259)]
      have hB : Nat.totient 259 = 216 := by
        rw [show 259 = 7 ^ 1 * 37 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 37)]
        have hB : Nat.totient 37 = 36 := by
          rw [show 37 = 37 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨415, by norm_num, ?_⟩
    have hφ : Nat.totient 415 = 328 := by
      rw [show 415 = 5 ^ 1 * 83 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 83)]
      have hB : Nat.totient 83 = 82 := by
        rw [show 83 = 83 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨280, by norm_num, ?_⟩
    have hφ : Nat.totient 280 = 96 := by
      rw [show 280 = 2 ^ 3 * 35 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 35)]
      have hB : Nat.totient 35 = 24 := by
        rw [show 35 = 5 ^ 1 * 7 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 7)]
        have hB : Nat.totient 7 = 6 := by
          rw [show 7 = 7 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨581, by norm_num, ?_⟩
    have hφ : Nat.totient 581 = 492 := by
      rw [show 581 = 7 ^ 1 * 83 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 83)]
      have hB : Nat.totient 83 = 82 := by
        rw [show 83 = 83 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨410, by norm_num, ?_⟩
    have hφ : Nat.totient 410 = 160 := by
      rw [show 410 = 2 ^ 1 * 205 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 205)]
      have hB : Nat.totient 205 = 160 := by
        rw [show 205 = 5 ^ 1 * 41 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 41)]
        have hB : Nat.totient 41 = 40 := by
          rw [show 41 = 41 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨267, by norm_num, ?_⟩
    have hφ : Nat.totient 267 = 176 := by
      rw [show 267 = 3 ^ 1 * 89 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 89)]
      have hB : Nat.totient 89 = 88 := by
        rw [show 89 = 89 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨380, by norm_num, ?_⟩
    have hφ : Nat.totient 380 = 144 := by
      rw [show 380 = 2 ^ 2 * 95 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 95)]
      have hB : Nat.totient 95 = 72 := by
        rw [show 95 = 5 ^ 1 * 19 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 19)]
        have hB : Nat.totient 19 = 18 := by
          rw [show 19 = 19 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨261, by norm_num, ?_⟩
    have hφ : Nat.totient 261 = 168 := by
      rw [show 261 = 3 ^ 2 * 29 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 29)]
      have hB : Nat.totient 29 = 28 := by
        rw [show 29 = 29 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨430, by norm_num, ?_⟩
    have hφ : Nat.totient 430 = 168 := by
      rw [show 430 = 2 ^ 1 * 215 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 215)]
      have hB : Nat.totient 215 = 168 := by
        rw [show 215 = 5 ^ 1 * 43 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 43)]
        have hB : Nat.totient 43 = 42 := by
          rw [show 43 = 43 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨623, by norm_num, ?_⟩
    have hφ : Nat.totient 623 = 528 := by
      rw [show 623 = 7 ^ 1 * 89 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 89)]
      have hB : Nat.totient 89 = 88 := by
        rw [show 89 = 89 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨288, by norm_num, ?_⟩
    have hφ : Nat.totient 288 = 96 := by
      rw [show 288 = 2 ^ 5 * 9 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 5) 9)]
      have hB : Nat.totient 9 = 6 := by
        rw [show 9 = 3 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1501, by norm_num, ?_⟩
    have hφ : Nat.totient 1501 = 1404 := by
      rw [show 1501 = 19 ^ 1 * 79 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (19 ^ 1) 79)]
      have hB : Nat.totient 79 = 78 := by
        rw [show 79 = 79 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨602, by norm_num, ?_⟩
    have hφ : Nat.totient 602 = 252 := by
      rw [show 602 = 2 ^ 1 * 301 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 301)]
      have hB : Nat.totient 301 = 252 := by
        rw [show 301 = 7 ^ 1 * 43 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 43)]
        have hB : Nat.totient 43 = 42 := by
          rw [show 43 = 43 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨279, by norm_num, ?_⟩
    have hφ : Nat.totient 279 = 180 := by
      rw [show 279 = 3 ^ 2 * 31 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 31)]
      have hB : Nat.totient 31 = 30 := by
        rw [show 31 = 31 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨500, by norm_num, ?_⟩
    have hφ : Nat.totient 500 = 200 := by
      rw [show 500 = 2 ^ 2 * 125 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 125)]
      have hB : Nat.totient 125 = 100 := by
        rw [show 125 = 5 ^ 3 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨485, by norm_num, ?_⟩
    have hφ : Nat.totient 485 = 384 := by
      rw [show 485 = 5 ^ 1 * 97 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 97)]
      have hB : Nat.totient 97 = 96 := by
        rw [show 97 = 97 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨462, by norm_num, ?_⟩
    have hφ : Nat.totient 462 = 120 := by
      rw [show 462 = 2 ^ 1 * 231 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 231)]
      have hB : Nat.totient 231 = 120 := by
        rw [show 231 = 3 ^ 1 * 77 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 77)]
        have hB : Nat.totient 77 = 60 := by
          rw [show 77 = 7 ^ 1 * 11 by norm_num]
          rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 11)]
          have hB : Nat.totient 11 = 10 := by
            rw [show 11 = 11 ^ 1 by norm_num]
            rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
            all_goals norm_num
          rw [hB]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨303, by norm_num, ?_⟩
    have hφ : Nat.totient 303 = 200 := by
      rw [show 303 = 3 ^ 1 * 101 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 101)]
      have hB : Nat.totient 101 = 100 := by
        rw [show 101 = 101 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1352, by norm_num, ?_⟩
    have hφ : Nat.totient 1352 = 624 := by
      rw [show 1352 = 2 ^ 3 * 169 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 169)]
      have hB : Nat.totient 169 = 156 := by
        rw [show 169 = 13 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨225, by norm_num, ?_⟩
    have hφ : Nat.totient 225 = 120 := by
      rw [show 225 = 3 ^ 2 * 25 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 25)]
      have hB : Nat.totient 25 = 20 := by
        rw [show 25 = 5 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨658, by norm_num, ?_⟩
    have hφ : Nat.totient 658 = 276 := by
      rw [show 658 = 2 ^ 1 * 329 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 329)]
      have hB : Nat.totient 329 = 276 := by
        rw [show 329 = 7 ^ 1 * 47 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 47)]
        have hB : Nat.totient 47 = 46 := by
          rw [show 47 = 47 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨515, by norm_num, ?_⟩
    have hφ : Nat.totient 515 = 408 := by
      rw [show 515 = 5 ^ 1 * 103 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 103)]
      have hB : Nat.totient 103 = 102 := by
        rw [show 103 = 103 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨324, by norm_num, ?_⟩
    have hφ : Nat.totient 324 = 108 := by
      rw [show 324 = 2 ^ 2 * 81 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 81)]
      have hB : Nat.totient 81 = 54 := by
        rw [show 81 = 3 ^ 4 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨321, by norm_num, ?_⟩
    have hφ : Nat.totient 321 = 212 := by
      rw [show 321 = 3 ^ 1 * 107 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 107)]
      have hB : Nat.totient 107 = 106 := by
        rw [show 107 = 107 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨350, by norm_num, ?_⟩
    have hφ : Nat.totient 350 = 120 := by
      rw [show 350 = 2 ^ 1 * 175 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 175)]
      have hB : Nat.totient 175 = 120 := by
        rw [show 175 = 5 ^ 2 * 7 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 2) 7)]
        have hB : Nat.totient 7 = 6 := by
          rw [show 7 = 7 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨231, by norm_num, ?_⟩
    have hφ : Nat.totient 231 = 120 := by
      rw [show 231 = 3 ^ 1 * 77 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 77)]
      have hB : Nat.totient 77 = 60 := by
        rw [show 77 = 7 ^ 1 * 11 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 11)]
        have hB : Nat.totient 11 = 10 := by
          rw [show 11 = 11 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨784, by norm_num, ?_⟩
    have hφ : Nat.totient 784 = 336 := by
      rw [show 784 = 2 ^ 4 * 49 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 4) 49)]
      have hB : Nat.totient 49 = 42 := by
        rw [show 49 = 7 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨545, by norm_num, ?_⟩
    have hφ : Nat.totient 545 = 432 := by
      rw [show 545 = 5 ^ 1 * 109 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 109)]
      have hB : Nat.totient 109 = 108 := by
        rw [show 109 = 109 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨530, by norm_num, ?_⟩
    have hφ : Nat.totient 530 = 208 := by
      rw [show 530 = 2 ^ 1 * 265 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 265)]
      have hB : Nat.totient 265 = 208 := by
        rw [show 265 = 5 ^ 1 * 53 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 53)]
        have hB : Nat.totient 53 = 52 := by
          rw [show 53 = 53 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨339, by norm_num, ?_⟩
    have hφ : Nat.totient 339 = 224 := by
      rw [show 339 = 3 ^ 1 * 113 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 113)]
      have hB : Nat.totient 113 = 112 := by
        rw [show 113 = 113 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨644, by norm_num, ?_⟩
    have hφ : Nat.totient 644 = 264 := by
      rw [show 644 = 2 ^ 2 * 161 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 161)]
      have hB : Nat.totient 161 = 132 := by
        rw [show 161 = 7 ^ 1 * 23 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 23)]
        have hB : Nat.totient 23 = 22 := by
          rw [show 23 = 23 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨297, by norm_num, ?_⟩
    have hφ : Nat.totient 297 = 180 := by
      rw [show 297 = 3 ^ 3 * 11 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 3) 11)]
      have hB : Nat.totient 11 = 10 := by
        rw [show 11 = 11 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨742, by norm_num, ?_⟩
    have hφ : Nat.totient 742 = 312 := by
      rw [show 742 = 2 ^ 1 * 371 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 371)]
      have hB : Nat.totient 371 = 312 := by
        rw [show 371 = 7 ^ 1 * 53 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 53)]
        have hB : Nat.totient 53 = 52 := by
          rw [show 53 = 53 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨539, by norm_num, ?_⟩
    have hφ : Nat.totient 539 = 420 := by
      rw [show 539 = 7 ^ 2 * 11 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 2) 11)]
      have hB : Nat.totient 11 = 10 := by
        rw [show 11 = 11 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨440, by norm_num, ?_⟩
    have hφ : Nat.totient 440 = 160 := by
      rw [show 440 = 2 ^ 3 * 55 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 55)]
      have hB : Nat.totient 55 = 40 := by
        rw [show 55 = 5 ^ 1 * 11 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 11)]
        have hB : Nat.totient 11 = 10 := by
          rw [show 11 = 11 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1331, by norm_num, ?_⟩
    have hφ : Nat.totient 1331 = 1210 := by
      rw [show 1331 = 11 ^ 3 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1634, by norm_num, ?_⟩
    have hφ : Nat.totient 1634 = 756 := by
      rw [show 1634 = 2 ^ 1 * 817 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 817)]
      have hB : Nat.totient 817 = 756 := by
        rw [show 817 = 19 ^ 1 * 43 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (19 ^ 1) 43)]
        have hB : Nat.totient 43 = 42 := by
          rw [show 43 = 43 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1243, by norm_num, ?_⟩
    have hφ : Nat.totient 1243 = 1120 := by
      rw [show 1243 = 11 ^ 1 * 113 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (11 ^ 1) 113)]
      have hB : Nat.totient 113 = 112 := by
        rw [show 113 = 113 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨988, by norm_num, ?_⟩
    have hφ : Nat.totient 988 = 432 := by
      rw [show 988 = 2 ^ 2 * 247 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 247)]
      have hB : Nat.totient 247 = 216 := by
        rw [show 247 = 13 ^ 1 * 19 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (13 ^ 1) 19)]
        have hB : Nat.totient 19 = 18 := by
          rw [show 19 = 19 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨625, by norm_num, ?_⟩
    have hφ : Nat.totient 625 = 500 := by
      rw [show 625 = 5 ^ 4 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨510, by norm_num, ?_⟩
    have hφ : Nat.totient 510 = 128 := by
      rw [show 510 = 2 ^ 1 * 255 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 255)]
      have hB : Nat.totient 255 = 128 := by
        rw [show 255 = 3 ^ 1 * 85 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 85)]
        have hB : Nat.totient 85 = 64 := by
          rw [show 85 = 5 ^ 1 * 17 by norm_num]
          rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 17)]
          have hB : Nat.totient 17 = 16 := by
            rw [show 17 = 17 ^ 1 by norm_num]
            rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
            all_goals norm_num
          rw [hB]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨255, by norm_num, ?_⟩
    have hφ : Nat.totient 255 = 128 := by
      rw [show 255 = 3 ^ 1 * 85 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 85)]
      have hB : Nat.totient 85 = 64 := by
        rw [show 85 = 5 ^ 1 * 17 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 17)]
        have hB : Nat.totient 17 = 16 := by
          rw [show 17 = 17 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨256, by norm_num, ?_⟩
    have hφ : Nat.totient 256 = 128 := by
      rw [show 256 = 2 ^ 8 by norm_num]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨273, by norm_num, ?_⟩
    have hφ : Nat.totient 273 = 144 := by
      rw [show 273 = 3 ^ 1 * 91 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 91)]
      have hB : Nat.totient 91 = 72 := by
        rw [show 91 = 7 ^ 1 * 13 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 13)]
        have hB : Nat.totient 13 = 12 := by
          rw [show 13 = 13 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨610, by norm_num, ?_⟩
    have hφ : Nat.totient 610 = 240 := by
      rw [show 610 = 2 ^ 1 * 305 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 305)]
      have hB : Nat.totient 305 = 240 := by
        rw [show 305 = 5 ^ 1 * 61 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 61)]
        have hB : Nat.totient 61 = 60 := by
          rw [show 61 = 61 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨635, by norm_num, ?_⟩
    have hφ : Nat.totient 635 = 504 := by
      rw [show 635 = 5 ^ 1 * 127 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 127)]
      have hB : Nat.totient 127 = 126 := by
        rw [show 127 = 127 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨580, by norm_num, ?_⟩
    have hφ : Nat.totient 580 = 224 := by
      rw [show 580 = 2 ^ 2 * 145 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 145)]
      have hB : Nat.totient 145 = 112 := by
        rw [show 145 = 5 ^ 1 * 29 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 29)]
        have hB : Nat.totient 29 = 28 := by
          rw [show 29 = 29 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨393, by norm_num, ?_⟩
    have hφ : Nat.totient 393 = 260 := by
      rw [show 393 = 3 ^ 1 * 131 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 131)]
      have hB : Nat.totient 131 = 130 := by
        rw [show 131 = 131 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨854, by norm_num, ?_⟩
    have hφ : Nat.totient 854 = 360 := by
      rw [show 854 = 2 ^ 1 * 427 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 427)]
      have hB : Nat.totient 427 = 360 := by
        rw [show 427 = 7 ^ 1 * 61 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 61)]
        have hB : Nat.totient 61 = 60 := by
          rw [show 61 = 61 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨351, by norm_num, ?_⟩
    have hφ : Nat.totient 351 = 216 := by
      rw [show 351 = 3 ^ 3 * 13 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 3) 13)]
      have hB : Nat.totient 13 = 12 := by
        rw [show 13 = 13 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨520, by norm_num, ?_⟩
    have hφ : Nat.totient 520 = 192 := by
      rw [show 520 = 2 ^ 3 * 65 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 65)]
      have hB : Nat.totient 65 = 48 := by
        rw [show 65 = 5 ^ 1 * 13 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 13)]
        have hB : Nat.totient 13 = 12 := by
          rw [show 13 = 13 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨917, by norm_num, ?_⟩
    have hφ : Nat.totient 917 = 780 := by
      rw [show 917 = 7 ^ 1 * 131 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 131)]
      have hB : Nat.totient 131 = 130 := by
        rw [show 131 = 131 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨570, by norm_num, ?_⟩
    have hφ : Nat.totient 570 = 144 := by
      rw [show 570 = 2 ^ 1 * 285 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 285)]
      have hB : Nat.totient 285 = 144 := by
        rw [show 285 = 3 ^ 1 * 95 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 95)]
        have hB : Nat.totient 95 = 72 := by
          rw [show 95 = 5 ^ 1 * 19 by norm_num]
          rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 19)]
          have hB : Nat.totient 19 = 18 := by
            rw [show 19 = 19 ^ 1 by norm_num]
            rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
            all_goals norm_num
          rw [hB]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨411, by norm_num, ?_⟩
    have hφ : Nat.totient 411 = 272 := by
      rw [show 411 = 3 ^ 1 * 137 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 137)]
      have hB : Nat.totient 137 = 136 := by
        rw [show 137 = 137 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨620, by norm_num, ?_⟩
    have hφ : Nat.totient 620 = 240 := by
      rw [show 620 = 2 ^ 2 * 155 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 155)]
      have hB : Nat.totient 155 = 120 := by
        rw [show 155 = 5 ^ 1 * 31 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 31)]
        have hB : Nat.totient 31 = 30 := by
          rw [show 31 = 31 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨285, by norm_num, ?_⟩
    have hφ : Nat.totient 285 = 144 := by
      rw [show 285 = 3 ^ 1 * 95 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 95)]
      have hB : Nat.totient 95 = 72 := by
        rw [show 95 = 5 ^ 1 * 19 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 19)]
        have hB : Nat.totient 19 = 18 := by
          rw [show 19 = 19 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨670, by norm_num, ?_⟩
    have hφ : Nat.totient 670 = 264 := by
      rw [show 670 = 2 ^ 1 * 335 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 335)]
      have hB : Nat.totient 335 = 264 := by
        rw [show 335 = 5 ^ 1 * 67 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 67)]
        have hB : Nat.totient 67 = 66 := by
          rw [show 67 = 67 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨363, by norm_num, ?_⟩
    have hφ : Nat.totient 363 = 220 := by
      rw [show 363 = 3 ^ 1 * 121 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 121)]
      have hB : Nat.totient 121 = 110 := by
        rw [show 121 = 11 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨432, by norm_num, ?_⟩
    have hφ : Nat.totient 432 = 144 := by
      rw [show 432 = 2 ^ 4 * 27 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 4) 27)]
      have hB : Nat.totient 27 = 18 := by
        rw [show 27 = 3 ^ 3 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨385, by norm_num, ?_⟩
    have hφ : Nat.totient 385 = 240 := by
      rw [show 385 = 5 ^ 1 * 77 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 77)]
      have hB : Nat.totient 77 = 60 := by
        rw [show 77 = 7 ^ 1 * 11 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 11)]
        have hB : Nat.totient 11 = 10 := by
          rw [show 11 = 11 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨938, by norm_num, ?_⟩
    have hφ : Nat.totient 938 = 396 := by
      rw [show 938 = 2 ^ 1 * 469 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 469)]
      have hB : Nat.totient 469 = 396 := by
        rw [show 469 = 7 ^ 1 * 67 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 67)]
        have hB : Nat.totient 67 = 66 := by
          rw [show 67 = 67 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨423, by norm_num, ?_⟩
    have hφ : Nat.totient 423 = 276 := by
      rw [show 423 = 3 ^ 2 * 47 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) 47)]
      have hB : Nat.totient 47 = 46 := by
        rw [show 47 = 47 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨868, by norm_num, ?_⟩
    have hφ : Nat.totient 868 = 360 := by
      rw [show 868 = 2 ^ 2 * 217 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 217)]
      have hB : Nat.totient 217 = 180 := by
        rw [show 217 = 7 ^ 1 * 31 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 31)]
        have hB : Nat.totient 31 = 30 := by
          rw [show 31 = 31 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1529, by norm_num, ?_⟩
    have hφ : Nat.totient 1529 = 1380 := by
      rw [show 1529 = 11 ^ 1 * 139 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (11 ^ 1) 139)]
      have hB : Nat.totient 139 = 138 := by
        rw [show 139 = 139 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨550, by norm_num, ?_⟩
    have hφ : Nat.totient 550 = 200 := by
      rw [show 550 = 2 ^ 1 * 275 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 275)]
      have hB : Nat.totient 275 = 200 := by
        rw [show 275 = 5 ^ 2 * 11 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 2) 11)]
        have hB : Nat.totient 11 = 10 := by
          rw [show 11 = 11 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨447, by norm_num, ?_⟩
    have hφ : Nat.totient 447 = 296 := by
      rw [show 447 = 3 ^ 1 * 149 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 149)]
      have hB : Nat.totient 149 = 148 := by
        rw [show 149 = 149 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨728, by norm_num, ?_⟩
    have hφ : Nat.totient 728 = 288 := by
      rw [show 728 = 2 ^ 3 * 91 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 91)]
      have hB : Nat.totient 91 = 72 := by
        rw [show 91 = 7 ^ 1 * 13 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 13)]
        have hB : Nat.totient 13 = 12 := by
          rw [show 13 = 13 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨453, by norm_num, ?_⟩
    have hφ : Nat.totient 453 = 300 := by
      rw [show 453 = 3 ^ 1 * 151 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 151)]
      have hB : Nat.totient 151 = 150 := by
        rw [show 151 = 151 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨490, by norm_num, ?_⟩
    have hφ : Nat.totient 490 = 168 := by
      rw [show 490 = 2 ^ 1 * 245 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 245)]
      have hB : Nat.totient 245 = 168 := by
        rw [show 245 = 5 ^ 1 * 49 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 49)]
        have hB : Nat.totient 49 = 42 := by
          rw [show 49 = 7 ^ 2 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨755, by norm_num, ?_⟩
    have hφ : Nat.totient 755 = 600 := by
      rw [show 755 = 5 ^ 1 * 151 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 151)]
      have hB : Nat.totient 151 = 150 := by
        rw [show 151 = 151 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1276, by norm_num, ?_⟩
    have hφ : Nat.totient 1276 = 560 := by
      rw [show 1276 = 2 ^ 2 * 319 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 319)]
      have hB : Nat.totient 319 = 280 := by
        rw [show 319 = 11 ^ 1 * 29 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (11 ^ 1) 29)]
        have hB : Nat.totient 29 = 28 := by
          rw [show 29 = 29 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1057, by norm_num, ?_⟩
    have hφ : Nat.totient 1057 = 900 := by
      rw [show 1057 = 7 ^ 1 * 151 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 151)]
      have hB : Nat.totient 151 = 150 := by
        rw [show 151 = 151 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1022, by norm_num, ?_⟩
    have hφ : Nat.totient 1022 = 432 := by
      rw [show 1022 = 2 ^ 1 * 511 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 511)]
      have hB : Nat.totient 511 = 432 := by
        rw [show 511 = 7 ^ 1 * 73 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 73)]
        have hB : Nat.totient 73 = 72 := by
          rw [show 73 = 73 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨471, by norm_num, ?_⟩
    have hφ : Nat.totient 471 = 312 := by
      rw [show 471 = 3 ^ 1 * 157 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 157)]
      have hB : Nat.totient 157 = 156 := by
        rw [show 157 = 157 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨800, by norm_num, ?_⟩
    have hφ : Nat.totient 800 = 320 := by
      rw [show 800 = 2 ^ 5 * 25 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 5) 25)]
      have hB : Nat.totient 25 = 20 := by
        rw [show 25 = 5 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨785, by norm_num, ?_⟩
    have hφ : Nat.totient 785 = 624 := by
      rw [show 785 = 5 ^ 1 * 157 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 157)]
      have hB : Nat.totient 157 = 156 := by
        rw [show 157 = 157 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨486, by norm_num, ?_⟩
    have hφ : Nat.totient 486 = 162 := by
      rw [show 486 = 2 ^ 1 * 243 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 243)]
      have hB : Nat.totient 243 = 162 := by
        rw [show 243 = 3 ^ 5 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1099, by norm_num, ?_⟩
    have hφ : Nat.totient 1099 = 936 := by
      rw [show 1099 = 7 ^ 1 * 157 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 157)]
      have hB : Nat.totient 157 = 156 := by
        rw [show 157 = 157 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨740, by norm_num, ?_⟩
    have hφ : Nat.totient 740 = 288 := by
      rw [show 740 = 2 ^ 2 * 185 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 185)]
      have hB : Nat.totient 185 = 144 := by
        rw [show 185 = 5 ^ 1 * 37 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 37)]
        have hB : Nat.totient 37 = 36 := by
          rw [show 37 = 37 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨357, by norm_num, ?_⟩
    have hφ : Nat.totient 357 = 192 := by
      rw [show 357 = 3 ^ 1 * 119 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 119)]
      have hB : Nat.totient 119 = 96 := by
        rw [show 119 = 7 ^ 1 * 17 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 17)]
        have hB : Nat.totient 17 = 16 := by
          rw [show 17 = 17 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨790, by norm_num, ?_⟩
    have hφ : Nat.totient 790 = 312 := by
      rw [show 790 = 2 ^ 1 * 395 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 395)]
      have hB : Nat.totient 395 = 312 := by
        rw [show 395 = 5 ^ 1 * 79 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 79)]
        have hB : Nat.totient 79 = 78 := by
          rw [show 79 = 79 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨455, by norm_num, ?_⟩
    have hφ : Nat.totient 455 = 288 := by
      rw [show 455 = 5 ^ 1 * 91 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 91)]
      have hB : Nat.totient 91 = 72 := by
        rw [show 91 = 7 ^ 1 * 13 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 13)]
        have hB : Nat.totient 13 = 12 := by
          rw [show 13 = 13 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨680, by norm_num, ?_⟩
    have hφ : Nat.totient 680 = 256 := by
      rw [show 680 = 2 ^ 3 * 85 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 85)]
      have hB : Nat.totient 85 = 64 := by
        rw [show 85 = 5 ^ 1 * 17 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 17)]
        have hB : Nat.totient 17 = 16 := by
          rw [show 17 = 17 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨345, by norm_num, ?_⟩
    have hφ : Nat.totient 345 = 176 := by
      rw [show 345 = 3 ^ 1 * 115 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 115)]
      have hB : Nat.totient 115 = 88 := by
        rw [show 115 = 5 ^ 1 * 23 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 23)]
        have hB : Nat.totient 23 = 22 := by
          rw [show 23 = 23 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨650, by norm_num, ?_⟩
    have hφ : Nat.totient 650 = 240 := by
      rw [show 650 = 2 ^ 1 * 325 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 325)]
      have hB : Nat.totient 325 = 240 := by
        rw [show 325 = 5 ^ 2 * 13 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 2) 13)]
        have hB : Nat.totient 13 = 12 := by
          rw [show 13 = 13 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨459, by norm_num, ?_⟩
    have hφ : Nat.totient 459 = 288 := by
      rw [show 459 = 3 ^ 3 * 17 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 3) 17)]
      have hB : Nat.totient 17 = 16 := by
        rw [show 17 = 17 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1036, by norm_num, ?_⟩
    have hφ : Nat.totient 1036 = 432 := by
      rw [show 1036 = 2 ^ 2 * 259 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 259)]
      have hB : Nat.totient 259 = 216 := by
        rw [show 259 = 7 ^ 1 * 37 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 37)]
        have hB : Nat.totient 37 = 36 := by
          rw [show 37 = 37 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1169, by norm_num, ?_⟩
    have hφ : Nat.totient 1169 = 996 := by
      rw [show 1169 = 7 ^ 1 * 167 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 167)]
      have hB : Nat.totient 167 = 166 := by
        rw [show 167 = 167 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨830, by norm_num, ?_⟩
    have hφ : Nat.totient 830 = 328 := by
      rw [show 830 = 2 ^ 1 * 415 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 415)]
      have hB : Nat.totient 415 = 328 := by
        rw [show 415 = 5 ^ 1 * 83 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 83)]
        have hB : Nat.totient 83 = 82 := by
          rw [show 83 = 83 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨375, by norm_num, ?_⟩
    have hφ : Nat.totient 375 = 200 := by
      rw [show 375 = 3 ^ 1 * 125 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 125)]
      have hB : Nat.totient 125 = 100 := by
        rw [show 125 = 5 ^ 3 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨560, by norm_num, ?_⟩
    have hφ : Nat.totient 560 = 192 := by
      rw [show 560 = 2 ^ 4 * 35 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 4) 35)]
      have hB : Nat.totient 35 = 24 := by
        rw [show 35 = 5 ^ 1 * 7 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 7)]
        have hB : Nat.totient 7 = 6 := by
          rw [show 7 = 7 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨865, by norm_num, ?_⟩
    have hφ : Nat.totient 865 = 688 := by
      rw [show 865 = 5 ^ 1 * 173 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 173)]
      have hB : Nat.totient 173 = 172 := by
        rw [show 173 = 173 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1162, by norm_num, ?_⟩
    have hφ : Nat.totient 1162 = 492 := by
      rw [show 1162 = 2 ^ 1 * 581 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 581)]
      have hB : Nat.totient 581 = 492 := by
        rw [show 581 = 7 ^ 1 * 83 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 83)]
        have hB : Nat.totient 83 = 82 := by
          rw [show 83 = 83 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1211, by norm_num, ?_⟩
    have hφ : Nat.totient 1211 = 1032 := by
      rw [show 1211 = 7 ^ 1 * 173 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 173)]
      have hB : Nat.totient 173 = 172 := by
        rw [show 173 = 173 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨820, by norm_num, ?_⟩
    have hφ : Nat.totient 820 = 320 := by
      rw [show 820 = 2 ^ 2 * 205 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 205)]
      have hB : Nat.totient 205 = 160 := by
        rw [show 205 = 5 ^ 1 * 41 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 41)]
        have hB : Nat.totient 41 = 40 := by
          rw [show 41 = 41 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨537, by norm_num, ?_⟩
    have hφ : Nat.totient 537 = 356 := by
      rw [show 537 = 3 ^ 1 * 179 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 179)]
      have hB : Nat.totient 179 = 178 := by
        rw [show 179 = 179 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨2054, by norm_num, ?_⟩
    have hφ : Nat.totient 2054 = 936 := by
      rw [show 2054 = 2 ^ 1 * 1027 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 1027)]
      have hB : Nat.totient 1027 = 936 := by
        rw [show 1027 = 13 ^ 1 * 79 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (13 ^ 1) 79)]
        have hB : Nat.totient 79 = 78 := by
          rw [show 79 = 79 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨399, by norm_num, ?_⟩
    have hφ : Nat.totient 399 = 216 := by
      rw [show 399 = 3 ^ 1 * 133 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 133)]
      have hB : Nat.totient 133 = 108 := by
        rw [show 133 = 7 ^ 1 * 19 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 19)]
        have hB : Nat.totient 19 = 18 := by
          rw [show 19 = 19 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨760, by norm_num, ?_⟩
    have hφ : Nat.totient 760 = 288 := by
      rw [show 760 = 2 ^ 3 * 95 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 95)]
      have hB : Nat.totient 95 = 72 := by
        rw [show 95 = 5 ^ 1 * 19 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 19)]
        have hB : Nat.totient 19 = 18 := by
          rw [show 19 = 19 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨905, by norm_num, ?_⟩
    have hφ : Nat.totient 905 = 720 := by
      rw [show 905 = 5 ^ 1 * 181 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 181)]
      have hB : Nat.totient 181 = 180 := by
        rw [show 181 = 181 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨890, by norm_num, ?_⟩
    have hφ : Nat.totient 890 = 352 := by
      rw [show 890 = 2 ^ 1 * 445 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 445)]
      have hB : Nat.totient 445 = 352 := by
        rw [show 445 = 5 ^ 1 * 89 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 89)]
        have hB : Nat.totient 89 = 88 := by
          rw [show 89 = 89 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨847, by norm_num, ?_⟩
    have hφ : Nat.totient 847 = 660 := by
      rw [show 847 = 7 ^ 1 * 121 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 121)]
      have hB : Nat.totient 121 = 110 := by
        rw [show 121 = 11 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨860, by norm_num, ?_⟩
    have hφ : Nat.totient 860 = 336 := by
      rw [show 860 = 2 ^ 2 * 215 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 215)]
      have hB : Nat.totient 215 = 168 := by
        rw [show 215 = 5 ^ 1 * 43 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 43)]
        have hB : Nat.totient 43 = 42 := by
          rw [show 43 = 43 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨405, by norm_num, ?_⟩
    have hφ : Nat.totient 405 = 216 := by
      rw [show 405 = 3 ^ 4 * 5 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 4) 5)]
      have hB : Nat.totient 5 = 4 := by
        rw [show 5 = 5 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1246, by norm_num, ?_⟩
    have hφ : Nat.totient 1246 = 528 := by
      rw [show 1246 = 2 ^ 1 * 623 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 623)]
      have hB : Nat.totient 623 = 528 := by
        rw [show 623 = 7 ^ 1 * 89 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 89)]
        have hB : Nat.totient 89 = 88 := by
          rw [show 89 = 89 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1991, by norm_num, ?_⟩
    have hφ : Nat.totient 1991 = 1800 := by
      rw [show 1991 = 11 ^ 1 * 181 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (11 ^ 1) 181)]
      have hB : Nat.totient 181 = 180 := by
        rw [show 181 = 181 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨576, by norm_num, ?_⟩
    have hφ : Nat.totient 576 = 192 := by
      rw [show 576 = 2 ^ 6 * 9 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 6) 9)]
      have hB : Nat.totient 9 = 6 := by
        rw [show 9 = 3 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨573, by norm_num, ?_⟩
    have hφ : Nat.totient 573 = 380 := by
      rw [show 573 = 3 ^ 1 * 191 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 191)]
      have hB : Nat.totient 191 = 190 := by
        rw [show 191 = 191 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨3002, by norm_num, ?_⟩
    have hφ : Nat.totient 3002 = 1404 := by
      rw [show 3002 = 2 ^ 1 * 1501 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 1501)]
      have hB : Nat.totient 1501 = 1404 := by
        rw [show 1501 = 19 ^ 1 * 79 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (19 ^ 1) 79)]
        have hB : Nat.totient 79 = 78 := by
          rw [show 79 = 79 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨507, by norm_num, ?_⟩
    have hφ : Nat.totient 507 = 312 := by
      rw [show 507 = 3 ^ 1 * 169 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 169)]
      have hB : Nat.totient 169 = 156 := by
        rw [show 169 = 13 ^ 2 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1204, by norm_num, ?_⟩
    have hφ : Nat.totient 1204 = 504 := by
      rw [show 1204 = 2 ^ 2 * 301 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 301)]
      have hB : Nat.totient 301 = 252 := by
        rw [show 301 = 7 ^ 1 * 43 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (7 ^ 1) 43)]
        have hB : Nat.totient 43 = 42 := by
          rw [show 43 = 43 ^ 1 by norm_num]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨965, by norm_num, ?_⟩
    have hφ : Nat.totient 965 = 768 := by
      rw [show 965 = 5 ^ 1 * 193 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 193)]
      have hB : Nat.totient 193 = 192 := by
        rw [show 193 = 193 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨870, by norm_num, ?_⟩
    have hφ : Nat.totient 870 = 224 := by
      rw [show 870 = 2 ^ 1 * 435 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 1) 435)]
      have hB : Nat.totient 435 = 224 := by
        rw [show 435 = 3 ^ 1 * 145 by norm_num]
        rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 145)]
        have hB : Nat.totient 145 = 112 := by
          rw [show 145 = 5 ^ 1 * 29 by norm_num]
          rw [Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 1) 29)]
          have hB : Nat.totient 29 = 28 := by
            rw [show 29 = 29 ^ 1 by norm_num]
            rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
            all_goals norm_num
          rw [hB]
          rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
          all_goals norm_num
        rw [hB]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨591, by norm_num, ?_⟩
    have hφ : Nat.totient 591 = 392 := by
      rw [show 591 = 3 ^ 1 * 197 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 197)]
      have hB : Nat.totient 197 = 196 := by
        rw [show 197 = 197 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨1000, by norm_num, ?_⟩
    have hφ : Nat.totient 1000 = 400 := by
      rw [show 1000 = 2 ^ 3 * 125 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 125)]
      have hB : Nat.totient 125 = 100 := by
        rw [show 125 = 5 ^ 3 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
  · refine ⟨597, by norm_num, ?_⟩
    have hφ : Nat.totient 597 = 396 := by
      rw [show 597 = 3 ^ 1 * 199 by norm_num]
      rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 1) 199)]
      have hB : Nat.totient 199 = 198 := by
        rw [show 199 = 199 ^ 1 by norm_num]
        rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
        all_goals norm_num
      rw [hB]
      rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]
      all_goals norm_num
    rw [hφ]
    all_goals norm_num
