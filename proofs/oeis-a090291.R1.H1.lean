import OMAReductions.R_oeis_a090291_R1

/-! Step `oeis-a090291.R1.H1`: for `1 ≤ n ≤ 3` there is a prime `p` whose least exponent is `n`.

Witnesses: `n = 1 ↦ p = 3` (`10 - 3 = 7`), `n = 2 ↦ p = 11` (`100 - 11 = 89`),
`n = 3 ↦ p = 23` (`1000 - 23 = 977`); in each case the truncated differences below `10^n` are not
prime. -/

theorem OMA.solution : OMA.R_oeis_a090291_R1.H1 := by
  intro n hn1 hn3
  interval_cases n
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · norm_num
    · intro k hk; interval_cases k; norm_num
  · refine ⟨11, by norm_num, ?_, ?_⟩
    · norm_num
    · intro k hk; interval_cases k <;> norm_num
  · refine ⟨23, by norm_num, ?_, ?_⟩
    · norm_num
    · intro k hk; interval_cases k <;> norm_num