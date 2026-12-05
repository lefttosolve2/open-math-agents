import OMAReductions.R_oeis_a232465_R1

lemma a232465_p1 : OMA.S_oeis_a232465.prime 1 = 2 := by
  show Nat.nth Nat.Prime 0 = 2
  exact Nat.nth_prime_zero_eq_two

lemma a232465_p2 : OMA.S_oeis_a232465.prime 2 = 3 := by
  show Nat.nth Nat.Prime 1 = 3
  exact Nat.nth_prime_one_eq_three

lemma a232465_p3 : OMA.S_oeis_a232465.prime 3 = 5 := by
  show Nat.nth Nat.Prime 2 = 5
  exact Nat.nth_prime_two_eq_five

lemma a232465_p4 : OMA.S_oeis_a232465.prime 4 = 7 := by
  show Nat.nth Nat.Prime 3 = 7
  exact Nat.nth_prime_three_eq_seven

lemma a232465_p5 : OMA.S_oeis_a232465.prime 5 = 11 := by
  show Nat.nth Nat.Prime 4 = 11
  exact Nat.nth_prime_four_eq_eleven

theorem OMA.solution : OMA.R_oeis_a232465_R1.H2 := by
  intro n hn
  rintro ⟨k, hk0, hk, hp⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl
  · omega
  · obtain rfl : k = 1 := by omega
    norm_num [a232465_p1, a232465_p2] at hp
  · have hk3 : k ≤ 3 := by omega
    interval_cases k <;>
      norm_num [a232465_p1, a232465_p2, a232465_p3, a232465_p4, a232465_p5] at hp
