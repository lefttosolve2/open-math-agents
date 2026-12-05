import OMAReductions.R_oeis_a086920_R1
import Mathlib

-- Step oeis-a086920.R1.H1: explicit witnesses k = 1, 3, 2, 3, 3, 3, 3 for n = 1..7; primality by norm_num.

namespace OMAHelp_a086920
open OMA.S_oeis_a086920
lemma pos_of (n k : ℕ) (hk : 0 < k) (hp : (followedByOne k n).Prime) : 0 < a n := by
  have hne : {k : ℕ | 0 < k ∧ (followedByOne k n).Prime}.Nonempty := ⟨k, hk, hp⟩
  exact (Nat.sInf_mem hne).1
end OMAHelp_a086920

open OMA.S_oeis_a086920 OMAHelp_a086920 in
theorem OMA.solution : OMA.R_oeis_a086920_R1.H1 := by
  intro n hn h7
  interval_cases n
  · exact pos_of 1 1 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact pos_of 2 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact pos_of 3 2 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact pos_of 4 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact pos_of 5 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact pos_of 6 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact pos_of 7 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
