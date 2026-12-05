import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2
import Mathlib

/-!
# Set cardinality and filter count on an interval

For a finset `B` of naturals, the elements of `B` lying in `Icc 1 n` form the
finset `B.filter (fun x => 1 ≤ x ∧ x ≤ n)`, whose cardinality is therefore the
`Set.ncard` of `(B : Set ℕ) ∩ Icc 1 n`.
-/

theorem OMA.solution :
    OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2.H2 := by
  intro B n
  rw [← Set.ncard_coe_finset (B.filter (fun x => 1 ≤ x ∧ x ≤ n))]
  congr 1
  ext x
  simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, Set.mem_Icc]
