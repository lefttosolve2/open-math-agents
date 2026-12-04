import OMAReductions.R_oeis_a086920_R1
import Mathlib

-- Credit: @wqty123

open OMA.S_oeis_a086920

lemma a_pos_of_witness {n k : ℕ} (hk : 0 < k) (hp : (followedByOne k n).Prime) : 0 < a n := by
  rw [a]
  have hmem : k ∈ {k : ℕ | 0 < k ∧ (followedByOne k n).Prime} := ⟨hk, hp⟩
  exact (Nat.sInf_mem ⟨k, hmem⟩).1

theorem OMA.solution : OMA.R_oeis_a086920_R1.H1 := by
  intro n hn hle
  interval_cases n
  · exact a_pos_of_witness (n := 1) (k := 1) (by norm_num) (by norm_num [followedByOne, repeated])
  · exact a_pos_of_witness (n := 2) (k := 3) (by norm_num) (by norm_num [followedByOne, repeated])
  · exact a_pos_of_witness (n := 3) (k := 2) (by norm_num) (by norm_num [followedByOne, repeated])
  · exact a_pos_of_witness (n := 4) (k := 3) (by norm_num) (by norm_num [followedByOne, repeated])
  · exact a_pos_of_witness (n := 5) (k := 3) (by norm_num) (by norm_num [followedByOne, repeated])
  · exact a_pos_of_witness (n := 6) (k := 3) (by norm_num) (by norm_num [followedByOne, repeated])
  · exact a_pos_of_witness (n := 7) (k := 3) (by norm_num) (by norm_num [followedByOne, repeated])
