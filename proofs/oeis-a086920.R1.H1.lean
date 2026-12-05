import OMAReductions.R_oeis_a086920_R1

-- Step oeis-a086920.R1.H1: hypothesis H1 of reduction oeis-a086920.R1
-- Credit: @58trgrgy2s-oss
-- a n = sInf of a set of positive k; for 1 ≤ n ≤ 7 the set is nonempty (witnesses k = 1,3,2,3,3,3,3 give primes 11, 331, 2221, 33331, ...), so sInf lies in it and is positive.

namespace OMA.P_oeis_a086920_R1_H1

theorem pos_of_wit (n k : ℕ) (hk : 0 < k) (hp : (OMA.S_oeis_a086920.followedByOne k n).Prime) :
    0 < OMA.S_oeis_a086920.a n := by
  unfold OMA.S_oeis_a086920.a
  exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ (OMA.S_oeis_a086920.followedByOne k n).Prime})
    ⟨k, hk, hp⟩).1

end OMA.P_oeis_a086920_R1_H1

theorem OMA.solution : OMA.R_oeis_a086920_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.P_oeis_a086920_R1_H1.pos_of_wit 1 1 (by norm_num) (by
      norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ])
  · exact OMA.P_oeis_a086920_R1_H1.pos_of_wit 2 3 (by norm_num) (by
      norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ])
  · exact OMA.P_oeis_a086920_R1_H1.pos_of_wit 3 2 (by norm_num) (by
      norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ])
  · exact OMA.P_oeis_a086920_R1_H1.pos_of_wit 4 3 (by norm_num) (by
      norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ])
  · exact OMA.P_oeis_a086920_R1_H1.pos_of_wit 5 3 (by norm_num) (by
      norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ])
  · exact OMA.P_oeis_a086920_R1_H1.pos_of_wit 6 3 (by norm_num) (by
      norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ])
  · exact OMA.P_oeis_a086920_R1_H1.pos_of_wit 7 3 (by norm_num) (by
      norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ])
