import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos1191.erdos_1191.parts.i.R2.H1.R3.H2`

For any finite set `S : Finset ℕ` of positive integers (`∀ a ∈ S, 1 ≤ a`) and any `x : ℕ`,
coercing `S.filter (· ≤ x)` to `Set ℕ` coincides with `(S : Set ℕ) ∩ Set.Icc 1 x`, so
`Set.ncard_coe_finset` identifies the filter cardinality with the set-intersection cardinality.
-/

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2 := by
  intro S hS x
  have hset : ((S.filter (· ≤ x) : Finset ℕ) : Set ℕ) = (S : Set ℕ) ∩ Set.Icc 1 x := by
    ext a
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨ha, hax⟩ => ⟨ha, hS a ha, hax⟩, fun ⟨ha, _, hax⟩ => ⟨ha, hax⟩⟩
  rw [← hset, Set.ncard_coe_finset]
