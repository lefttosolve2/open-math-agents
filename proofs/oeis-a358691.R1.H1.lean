import OMAReductions.R_oeis_a358691_R1

open OMA.S_oeis_a358691

lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (by norm_num : Nat.Prime 17)
lemma nth_prime_eight : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (by norm_num : Nat.Prime 23)

theorem OMA.solution : OMA.R_oeis_a358691_R1.H1 := by
  unfold OMA.R_oeis_a358691_R1.H1
  intro n hn hnle
  interval_cases n <;>
    norm_num [g, s, Nat.nth_prime_zero_eq_two, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_four_eq_eleven, nth_prime_six, nth_prime_eight]
