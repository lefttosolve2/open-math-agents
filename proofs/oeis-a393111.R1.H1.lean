import OMAReductions.R_oeis_a393111_R1

/-- `simp` evaluates the decimal digits of each `b ^ k` and compares them with their reverse;
`b = 10, 20` contradict `b % 10 ≠ 0`. -/
theorem OMA.solution : OMA.R_oeis_a393111_R1.H1 := by
  intro b k hb1 hb2 hk1 hk2 hb10
  interval_cases b <;> interval_cases k <;> simp_all [List.Palindrome.iff_reverse_eq]
