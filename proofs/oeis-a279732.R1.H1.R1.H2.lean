import OMAReductions.R_oeis_a279732_R1_H1_R1

/-!
Factorial-shift identity from the parent step of this reduction. Pure arithmetic:
if `j + 1 = T + c + r'` and `s + r * j! + 1 = (j+1)!` then the displayed
`(j+2)!` identity follows. Credit: the merged parent proof (@Alewawa).
-/

theorem OMA.solution : OMA.R_oeis_a279732_R1_H1_R1.H2 := by
  intro j T c r r' s hT hS
  have hS' : s + r * j.factorial + 1 = (j + 1) * j.factorial := by
    rw [Nat.factorial_succ j] at hS
    exact hS
  rw [Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  nlinarith [hT, hS']
