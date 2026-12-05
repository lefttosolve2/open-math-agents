import OMAReductions.R_oeis_a254573_R1

-- Step oeis-a254573.R1.H2: hypothesis H2 of reduction oeis-a254573.R1
-- Credit: @markgoho
-- H2 := ∀ n ∈ {0, 1, 4, 6, 10, 11, 23}, a n = 1
--
-- Method: `a n` is the cardinality of a decidable filter over a finite box, so each of the
-- seven values is evaluated by the kernel.

theorem OMA.solution : OMA.R_oeis_a254573_R1.H2 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
