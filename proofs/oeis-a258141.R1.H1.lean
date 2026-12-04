import OMAReductions.R_oeis_a258141_R1

/-- For each `0 < n ≤ 250` some `r ≤ 5` and prime `p < 14` work with `q = n + r - p^2`; the
bounded statement is decided by the kernel. -/
theorem OMA.solution : OMA.R_oeis_a258141_R1.H1 := by
  have : ∀ n < 251, 0 < n → ∃ r < 6, ∃ p < 14, p.Prime ∧ (2 * p + 3).Prime ∧ p ^ 2 ≤ n + r ∧
      (n + r - p ^ 2).Prime := by
    decide +kernel
  intro n hn h
  obtain ⟨r, hr, p, -, hp, h3, hl, hq⟩ := this n (by omega) h
  exact ⟨r, by omega, p, _, hp, hq, h3, by omega⟩
