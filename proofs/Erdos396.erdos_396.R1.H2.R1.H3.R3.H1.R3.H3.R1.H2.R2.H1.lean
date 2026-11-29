import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2.H1 := by
  intro a L p
  have hprod : (a + L).descFactorial L = ∏ i ∈ Finset.range L, (a + i + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    refine Finset.prod_bij (fun i _ => L - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨L - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi; omega
  rw [hprod, Nat.factorization_prod (fun i _ => by omega), Finsupp.finsetSum_apply]
