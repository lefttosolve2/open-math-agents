import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H1
-- Credit: @dogaozden

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2.H1 := by
  intro p n k hp hk
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
    simp only [Finset.mem_range] at hi; omega), Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (Nat.factorization_def _ hp).symm

