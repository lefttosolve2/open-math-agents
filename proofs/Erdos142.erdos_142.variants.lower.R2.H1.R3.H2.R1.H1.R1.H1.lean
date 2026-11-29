import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H1.R1
-- Credit: @weed1231
-- Monotonicity in N: every admissible set for {1..M} is admissible for {1..N} when M ≤ N,
-- and both families of cardinalities are nonempty and bounded by N.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1.H1 := by
  intro k M N hMN
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup
  · refine ⟨N, ?_⟩
    rintro m ⟨S, hS, _, rfl⟩
    exact (Finset.card_le_card hS).trans (by simp)
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hAP
    rw [Finset.coe_empty, Set.subset_empty_iff] at ht
    subst ht
    have h0 := hAP.card
    rw [← Set.encard, Set.encard_empty] at h0
    rw [← h0]
    exact zero_le
  · rintro m ⟨S, hS, hfree, rfl⟩
    exact ⟨S, hS.trans (Finset.Icc_subset_Icc le_rfl hMN), hfree, rfl⟩
