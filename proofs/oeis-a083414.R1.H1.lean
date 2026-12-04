import OMAReductions.R_oeis_a083414_R1

-- Step oeis-a083414.R1.H1: hypothesis H1 of reduction oeis-a083414.R1
-- Credit: @faddat
-- Finite case check: for each n ≤ 30 and each k ≤ n coprime to n we exhibit a small i with i * n + k prime.

theorem OMA.solution : OMA.R_oeis_a083414_R1.H1 := by
  intro n hn h1 k hk1 hkn hc
  interval_cases n <;> interval_cases k <;>
    first
      | (exfalso; revert hc; decide)
      | (refine ⟨0, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done)
      | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done)
