import OMAReductions.R_oeis_a358692_R1

open OMA.S_oeis_a358692

private lemma nth_prime_one : Nat.nth Nat.Prime 1 = 3 := by
  have h1 : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h1]
  exact Nat.nth_count (by decide)

private lemma nth_prime_three : Nat.nth Nat.Prime 3 = 7 := by
  have h3 : Nat.count Nat.Prime 7 = 3 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← h3]
  exact Nat.nth_count (by decide)

theorem OMA.solution : OMA.R_oeis_a358692_R1.H2 := by
  dsimp [OMA.R_oeis_a358692_R1.H2, g, s]
  rw [nth_prime_one, nth_prime_three]
  norm_num
