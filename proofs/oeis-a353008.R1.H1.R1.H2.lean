import OMAReductions.R_oeis_a353008_R1_H1_R1

open OMA.R_oeis_a353008_R1_H1_R1 in
theorem OMA.solution : OMA.R_oeis_a353008_R1_H1_R1.H2 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  refine ⟨3307, by norm_num, ?_⟩; rw [show 3307 ^ 2 + 1 = 2 * 5 ^ 4 * 13 * 673 by norm_num]; rotate_left
  refine ⟨92682, by norm_num, ?_⟩; rw [show 92682 ^ 2 + 1 = 5 ^ 6 * 13 ^ 2 * 3253 by norm_num]; rotate_left
  refine ⟨3626068, by norm_num, ?_⟩; rw [show 3626068 ^ 2 + 1 = 5 ^ 10 * 37 * 36389 by norm_num]; rotate_left
  refine ⟨313932, by norm_num, ?_⟩; rw [show 313932 ^ 2 + 1 = 5 ^ 4 * 13 ^ 4 * 5521 by norm_num]; rotate_left
  refine ⟨120813568, by norm_num, ?_⟩; rw [show 120813568 ^ 2 + 1 = 5 ^ 12 * 13 * 4598837 by norm_num]; rotate_left
  refine ⟨16693, by norm_num, ?_⟩; rw [show 16693 ^ 2 + 1 = 2 * 5 ^ 6 * 37 * 241 by norm_num]; rotate_left
  all_goals simp (disch := norm_num) only [Nat.Coprime.card_divisors_mul, card_divisors_prime_pow,
    card_divisors_prime] <;> norm_num
