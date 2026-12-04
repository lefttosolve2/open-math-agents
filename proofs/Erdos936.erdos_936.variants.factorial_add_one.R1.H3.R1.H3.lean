import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1
import Mathlib.NumberTheory.Primorial

-- Credit: @wqty123

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1_H3_R1.H3 := by
  intro n
  unfold primorial
  refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
    exact ⟨Nat.lt_succ_of_le (hprime.dvd_factorial.mp hdvd), hprime⟩
  · intro p hp _
    exact ((Finset.mem_filter.mp hp).2).one_le
