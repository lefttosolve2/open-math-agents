import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R2

-- Step Erdos470.erdos_470.parts.i.R2.H2.R2.H1: hypothesis H1 of reduction
-- Erdos470.erdos_470.parts.i.R2.H2.R2 (merged, credit for the reduction: upstream author).
-- The statement is a general bookkeeping lemma: a subset S of the divisors of n whose element sum
-- is E consists of numbers that divide n (hence are coprime to any M coprime to n) and are at
-- most E (each is one nonnegative summand of the sum E).

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H1 := by
  intro n M E hcop S hS hsum d hd
  rw [Finset.mem_filter, Finset.mem_range]
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors (hS hd)
  have hdM : d.Coprime M := hcop.coprime_dvd_left hdvd
  have hdle : d ≤ E := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun x => x) (fun i _ => Nat.zero_le i) hd
  exact ⟨Nat.lt_succ_of_le hdle, hdM⟩
