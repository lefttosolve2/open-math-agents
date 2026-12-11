import OMAReductions.R_oeis_a279732_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a279732_R1_H1_R1.H2 := by
  intro j T c r r' s hj hs
  have h1 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
  have h2 : (j + 2).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ (j + 1)
  calc
    s + ((T + c) * (j + 1) + r) * j.factorial + r' * (j + 1).factorial + 1
        = (s + r * j.factorial + 1) + (T + c) * ((j + 1) * j.factorial) +
            r' * (j + 1).factorial := by ring
    _ = (j + 1).factorial + (T + c) * (j + 1).factorial + r' * (j + 1).factorial := by
          rw [hs, ← h1]
    _ = (1 + (T + c + r')) * (j + 1).factorial := by ring
    _ = (1 + (j + 1)) * (j + 1).factorial := by rw [← hj]
    _ = (j + 2) * (j + 1).factorial := by ring
    _ = (j + 2).factorial := h2.symm
