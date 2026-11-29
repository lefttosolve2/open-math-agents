import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction
-- Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R2 (exact center-fiber decomposition of concurrent quadruples)
-- Credit: @A5omics

/-!
Double counting. For `q ∈ Q` the two lines `line[q.1.1, q.2.1]` and `line[q.1.2, q.2.2]` are
different, and `Q`'s defining clause gives some admissible center `z ∈ W`. Two different centers
`z ≠ z'` on both lines would give `line[z, z'] = line[q.1.1, q.2.1]` and
`line[z, z'] = line[q.1.2, q.2.2]` (`affineSpan_pair_eq_of_mem_of_mem_of_ne`), so the lines would be
equal. Hence every `q ∈ Q` has exactly one center in `W`, and swapping the two sums gives the identity.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro U V W Q
  have key : ∀ q ∈ Q, (W.filter (fun z => z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card = 1 := by
    intro q hq
    simp only [Q, Finset.mem_filter] at hq
    obtain ⟨_, _, _, hlines, z, hzW, hz⟩ := hq
    apply le_antisymm
    · rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      by_contra hab
      apply hlines
      rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hab,
        affineSpan_pair_eq_of_mem_of_mem_of_ne ha.2.2.2.2.2.2 hb.2.2.2.2.2.2 hab]
    · exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzW, hz⟩⟩
  rw [Finset.card_eq_sum_ones, ← Finset.sum_congr rfl key]
  simp only [Finset.card_filter]
  exact Finset.sum_comm
