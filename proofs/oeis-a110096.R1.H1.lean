import OMAReductions.R_oeis_a110096_R1
import Mathlib

-- Step oeis-a110096.R1.H1: explicit witnesses k = 1, 1, 3, 3, 15, 15, 1605, 1605 for n = 1..8; primality by norm_num.

namespace OMAHelp_a110096
open OMA.S_oeis_a110096
lemma pos_of (n k : ℕ) (h : IsValid n k) : 0 < a n := by
  classical
  have he : ∃ k : ℕ, IsValid n k := ⟨k, h⟩
  unfold a
  rw [dif_pos he]
  exact (Nat.find_spec he).1
end OMAHelp_a110096

open OMA.S_oeis_a110096 OMAHelp_a110096 in
theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  intro n hn h8
  interval_cases n
  · exact pos_of 1 1 ⟨by norm_num, by decide⟩
  · exact pos_of 2 1 ⟨by norm_num, by decide⟩
  · exact pos_of 3 3 ⟨by norm_num, by decide⟩
  · exact pos_of 4 3 ⟨by norm_num, by decide⟩
  · exact pos_of 5 15 ⟨by norm_num, by decide⟩
  · exact pos_of 6 15 ⟨by norm_num, by decide⟩
  · exact pos_of 7 1605 ⟨by norm_num, fun i hi => by simp only [Finset.mem_Icc] at hi; obtain ⟨h1, h2⟩ := hi; interval_cases i <;> norm_num⟩
  · exact pos_of 8 1605 ⟨by norm_num, fun i hi => by simp only [Finset.mem_Icc] at hi; obtain ⟨h1, h2⟩ := hi; interval_cases i <;> norm_num⟩
