import OMAReductions.R_OeisA401006_eventually_prime_R1_H1_R1

-- Step OeisA401006.eventually_prime.R1.H1.R1.H1: hypothesis H1 of reduction OeisA401006.eventually_prime.R1.H1.R1
-- Credit: @josephabickel (reusing `bounded_entry` from merged reduction OeisA401006.eventually_prime.R1.H1.R1, PR #113772)
-- H1 := ∀ n : ℕ, 2≤n → ∃ t≤5,   ((a^[t]) n).Prime ∨ ((a^[t]) n).Coprime 30

theorem OMA.solution : OMA.R_OeisA401006_eventually_prime_R1_H1_R1.H1 :=
  OMA.R_OeisA401006_eventually_prime_R1_H1_R1.bounded_entry
