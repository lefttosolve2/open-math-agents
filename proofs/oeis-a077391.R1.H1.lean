import OMAReductions.R_oeis_a077391_R1

namespace GoodPrimeSearch

open OMA.S_oeis_a077391

theorem ne_zero (n k : ℕ) (hk : k < 9 * 10 ^ (n - 1)) (hg : goodF n n (10 ^ (n - 1) + k) = true) :
    a n ≠ 0 := by
  unfold a
  cases h : (List.range (9 * 10 ^ (n - 1))).find? (fun k => goodF n n (10 ^ (n - 1) + k)) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd hg (h k (List.mem_range.2 hk))
  | some j =>
    have : 0 < 10 ^ (n - 1) := pow_pos (by omega) _
    show 10 ^ (n - 1) + j ≠ 0
    omega

end GoodPrimeSearch

theorem OMA.solution : OMA.R_oeis_a077391_R1.H1 := by
  constructor
  · refine GoodPrimeSearch.ne_zero 1 1 (by norm_num) ?_
    show (if 1 ≤ 2 then decide (Nat.Prime (10 ^ (1 - 1) + 1)) else _) = true
    rw [if_pos (by omega)]
    exact decide_eq_true (by norm_num)
  · refine GoodPrimeSearch.ne_zero 2 1 (by norm_num) ?_
    show (if 2 ≤ 2 then decide (Nat.Prime (10 ^ (2 - 1) + 1)) else _) = true
    rw [if_pos (by omega)]
    exact decide_eq_true (by norm_num)
