import OMAReductions.R_oeis_a285493_R1

-- Step oeis-a285493.R1.H1
/-! Positivity is the first clause of `Spec`; injectivity on the positive indices follows from
the second clause (a later value differs from every earlier one). -/

theorem OMA.solution : OMA.R_oeis_a285493_R1.H1 := by
  intro a ha
  refine ⟨fun n hn => (ha n hn).1, ?_⟩
  intro m hm n hn hmn
  simp only [Set.mem_setOf_eq] at hm hn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (ha n hn).2.1 m hm h hmn
  · exact (ha m hm).2.1 n hn h hmn.symm
