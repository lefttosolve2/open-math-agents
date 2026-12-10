import OMAReductions.R_oeis_a348319_R1

/-! Step `oeis-a348319.R1.H1`: no `n^k` with `1 < n ≤ 10` and `5 ≤ k ≤ 6` is a decimal palindrome.
A finite check over 18 cases. -/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a348319_R1.H1 := by
  intro n k hn hk1 hn10 hk6
  interval_cases n <;> interval_cases k <;>
    (unfold OMA.S_oeis_a348319.IsDecimalPalindrome; decide)