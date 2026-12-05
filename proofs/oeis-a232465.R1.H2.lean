import OMAReductions.R_oeis_a232465_R1

open OMA.S_oeis_a232465

theorem OMA.solution : OMA.R_oeis_a232465_R1.H2 := by
  have p1 : prime 1 = 2 := Nat.nth_prime_zero_eq_two
  have p2 : prime 2 = 3 := Nat.nth_prime_one_eq_three
  have p3 : prime 3 = 5 := Nat.nth_prime_two_eq_five
  have p4 : prime 4 = 7 := Nat.nth_prime_three_eq_seven
  have p5 : prime 5 = 11 := Nat.nth_prime_four_eq_eleven
  intro n hn
  rintro ⟨k, hk, h2k, hp⟩
  have hn' : n = 1 ∨ n = 3 ∨ n = 6 := by simpa using hn
  rcases hn' with rfl | rfl | rfl
  · omega
  · have : k = 1 := by omega
    subst this
    rw [show 3 - 1 = 2 by norm_num, p1, p2] at hp
    exact absurd hp (by norm_num)
  · have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [show 6 - 1 = 5 by norm_num, p1, p5] at hp
      exact absurd hp (by norm_num)
    · rw [show 6 - 2 = 4 by norm_num, p2, p4] at hp
      exact absurd hp (by norm_num)
    · rw [show 6 - 3 = 3 by norm_num, p3] at hp
      exact absurd hp (by norm_num)
