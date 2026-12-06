import OMAReductions.R_oeis_a232465_R1

-- Step oeis-a232465.R1.H2
/-! `n = 1`: no `k`. `n = 3`: `k = 1` gives `2 + 3 - 1 = 4`. `n = 6`: `k = 1, 2, 3` give
`2 + 11 - 1 = 12`, `3 + 7 - 1 = 9`, `5 + 5 - 1 = 9`; none is prime. -/

theorem OMA.solution : OMA.R_oeis_a232465_R1.H2 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rintro ⟨k, hk0, hk2, hp⟩
  simp only [OMA.S_oeis_a232465.prime] at hp
  rcases hn with rfl | rfl | rfl
  · omega
  · obtain rfl : k = 1 := by omega
    norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three] at hp
  · have hk3 : k ≤ 3 := by omega
    interval_cases k <;>
      norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
        Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven] at hp
