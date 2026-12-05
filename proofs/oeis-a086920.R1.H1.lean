import OMAReductions.R_oeis_a086920_R1
import Mathlib

open OMA.S_oeis_a086920 in
theorem OMA.solution : OMA.R_oeis_a086920_R1.H1 := by
  intro n hn hn7
  have key : ∀ k : ℕ, 0 < k → (followedByOne k n).Prime → 0 < a n := by
    intro k hk hp
    have hne : ({k : ℕ | 0 < k ∧ (followedByOne k n).Prime} : Set ℕ).Nonempty := ⟨k, hk, hp⟩
    exact (Nat.sInf_mem hne).1
  interval_cases n
  · exact key 1 (by norm_num) (by norm_num [followedByOne, repeated])
  · exact key 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 2 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
  · exact key 3 (by norm_num) (by norm_num [followedByOne, repeated, Finset.sum_range_succ])
