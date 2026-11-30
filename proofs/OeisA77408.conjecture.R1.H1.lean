import OMAReductions.R_OeisA77408_conjecture_R1

-- Credit: @dogaozden

theorem OMA.R_OeisA77408_conjecture_R1.H1_holds : OMA.R_OeisA77408_conjecture_R1.H1 := by
  intro n hn
  unfold OeisA77408.IsBasePalindrome
  interval_cases n <;> decide +kernel
