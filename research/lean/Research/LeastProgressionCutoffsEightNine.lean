import Research.LeastProgressionCutoffs
import Research.SophieGermainCoverEightNine

namespace A066818

/-- Every progression with at most eight distinct prime factors has an
available prime index at most 74, and some progression first attains 74. -/
theorem least_cutoff_eight : IsLeast {K : ℕ | ProgressionCutoff 8 K} 74 :=
  least_of_prefix_escape (fun i => partialSum_longPrefix ⟨i.val, by have := i.isLt; omega⟩)
    SophieCoveringBudgets.escapes_eight (by decide) first_prime_index_74.1 first_prime_index_74.2

/-- The least uniform bound for nine distinct prime factors is 85. -/
theorem least_cutoff_nine : IsLeast {K : ℕ | ProgressionCutoff 9 K} 85 :=
  least_of_prefix_escape (fun i => partialSum_longPrefix ⟨i.val, by have := i.isLt; omega⟩)
    SophieCoveringBudgets.escapes_nine (by decide) first_prime_index_85.1 first_prime_index_85.2

end A066818

#print axioms A066818.least_cutoff_eight
#print axioms A066818.least_cutoff_nine
