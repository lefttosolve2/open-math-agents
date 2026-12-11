import OMAReductions.R_oeis_a185091_R2_H2_R1_H2_R1
import Mathlib

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H2_R1_H2_R1.H2 := by
  intro N h1 h2 x0 x1
  suffices h : ∃ q, q.Prime ∧ (N - 2 * q).Prime ∧ 2 * q ≤ N by
    obtain ⟨q, a, b, c⟩ := h
    exact ⟨N - 2 * q, q, b, a, by omega⟩
  interval_cases N <;> norm_num [Nat.odd_iff] at x0 <;> norm_num at x1 <;> first
    | (use 2; norm_num; done)
    | (use 5; norm_num; done)
    | (use 7; norm_num; done)
    | (use 11; norm_num; done)
    | (use 13; norm_num; done)
    | (use 17; norm_num; done)
    | (use 19; norm_num; done)
    | (use 23; norm_num; done)
    | (use 29; norm_num; done)
    | (use 31; norm_num; done)
    | (use 37; norm_num; done)
    | (use 41; norm_num; done)
    | (use 43; norm_num; done)
    | (use 47; norm_num; done)
    | (use 53; norm_num; done)
    | (use 79; norm_num; done)
