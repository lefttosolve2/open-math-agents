import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1.H3 := by
  intro n
  unfold primorial
  refine Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => ?_) (fun p hp _ => ?_)
  · have h := Nat.prime_of_mem_primeFactors hp
    have h2 := (Nat.Prime.dvd_factorial h).1 (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
  · exact (Finset.mem_filter.mp hp).2.pos
