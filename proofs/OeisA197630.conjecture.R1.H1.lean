import OMAReductions.R_OeisA197630_conjecture_R1

/-! The five recorded Lerch quotients at indices 2 through 6 eliminate all small cases. -/
-- Credit: @jaredwilder

theorem OMA.solution : OMA.R_OeisA197630_conjecture_R1.H1 := by
  intro n hn hsmall hprime
  interval_cases n
  · rw [OeisA197630.a_2] at hprime
    exact (Nat.not_prime_zero hprime).elim
  · exact OeisA197630.a_3
  · rw [OeisA197630.a_4] at hprime
    norm_num at hprime
  · rw [OeisA197630.a_5] at hprime
    norm_num at hprime
  · rw [OeisA197630.a_6] at hprime
    norm_num at hprime
